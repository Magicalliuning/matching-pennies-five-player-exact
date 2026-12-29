import TieNetwork

/-! A variance constraint for a response on the external inputs.
The test function takes two values, one on each level of the response. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {F : Kernel}
  {u₀ m B U V C D : ℝ}

lemma envelope (p : Bias) (F : Kernel) : Envelope p F (ms p F) := by
  intro Y hy
  have he : ms p Y≤avg p Y := avg_mono p fun z => pow_le_of_le_one (hy z).1 (hy z).2 (by decide)
  rw [mul_comm]
  exact (Porch.pair_sq _ _ _).trans (mul_le_mul_of_nonneg_left he (ms_nn _ _))

lemma outer (p : Bias) (t : Tab) (r : Triangle) (b : Bool)
    (hF : Uses (internal r.teamᶜ)ᶜ F) :
    crossPay t p b r.teamᶜ F ^ 2 ≤ rest t p (!b) r.team ^ 4 * ms p F := by
  have hc : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  rw [show rest t p (!b) r.team ^ 4 = (rest t p (!b) r.team^2)^2 by ring]
  exact ((envelope p F).outer (ms_nn _ _) hF t (!b)).trans
    (mul_le_mul_of_nonneg_right
      (prod_four hc (fun _ => avg_nonneg (fun _ => (face_range _ _).1) _)) (ms_nn _ _))

def energy (B U m : ℝ) := (1-m)*U^2 + m*(B-U)^2
def scale (B U m : ℝ) (F : Kernel) : Kernel :=
  fun z => ((1-m)*U)*F z+(m*(B-U))*(1-F z)

lemma scale_mean (r : Triangle) (p : Bias) (t : Tab) (b : Bool) (F : Kernel)
    (hb : back t p b r.teamᶜ=B) (hu : crossPay t p b r.teamᶜ F=U) (m : ℝ) :
    crossPay t p b r.teamᶜ (scale B U m F)=energy B U m := by
  unfold crossPay Soft.pay at hu ⊢
  unfold back at hb
  unfold scale
  simp only [add_mul,mul_assoc,avg_add,avg_left,sub_mul,one_mul,avg_sub,hu,hb]
  unfold energy
  ring

lemma scale_sq (p : Bias) (hp : ∀ z, F z=0 ∨ F z=1)
    (hm : avg p F=m) (B U : ℝ) :
    ms p (scale B U m F)=m*(1-m)*energy B U m := by
  have he : (fun z => scale B U m F z^2) =
      (fun z => ((1-m)*U)^2*F z + (m*(B-U))^2*(1-F z)) := by
    funext z
    rcases hp z with h|h <;> simp [scale,h]
  rw [ms,he,avg_law,avg_compl,hm]
  unfold energy
  ring

theorem variance (r : Triangle) (p : Bias) (t : Tab) (b : Bool)
    (hp : ∀ z, F z=0 ∨ F z=1) (hF : Uses (internal r.teamᶜ)ᶜ F)
    (hb : back t p b r.teamᶜ=B) (hu : crossPay t p b r.teamᶜ F=U) (hm : avg p F=m) :
    (U-m*B)^2 ≤ (rest t p (!b) r.team^4-B^2)*m*(1-m) := by
  have hh : Uses (internal r.teamᶜ)ᶜ (scale B U m F) := by
    intro x y he; unfold scale;rw [hF x y he]
  have ht := outer p t r b hh
  rw [scale_mean r p t b F hb hu m,scale_sq p hp hm] at ht
  have hr : m∈Set.Icc (0:ℝ) 1 := hm ▸ Soft.avg_unit p (binary_unit hp)
  have h0 : energy B U m ≤ rest t p (!b) r.team^4*(m*(1-m)) := by
    rcases le_or_gt (energy B U m) 0 with h|h
    · exact h.trans (mul_nonneg (by positivity) (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)))
    apply le_of_mul_le_mul_right _ h
    linarith only [ht]
  unfold energy at h0
  linarith only [h0]

lemma eliminate (hb : 0<B) (hu : U∈Set.Icc (0:ℝ) B) (hm : m∈Set.Icc (0:ℝ) 1)
    (hd : 0≤D) (h : (U-m*B)^2≤D*m*(1-m))
    (hv : 0≤V) (hc : 0≤C) (hj : C≤m*V) :
    (max 0 (C*B-U*V))^2 ≤ D*C*(V-C) := by
  have hv' : C≤V := hj.trans (mul_le_of_le_one_left hv hm.2)
  rcases le_or_gt (C*B-U*V) 0 with h0|h0
  · rw [max_eq_left h0,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (mul_nonneg hd hc) (sub_nonneg.mpr hv')
  rw [max_eq_right h0.le]
  have hp : 0<C := pos_of_mul_pos_left
    ((mul_nonneg hu.1 hv).trans_lt (sub_pos.mp h0)) hb.le
  have h1 : 0<m := pos_of_mul_pos_left (hp.trans_le hj) hv
  have h2 : m*(C*B-U*V)≤C*(m*B-U) := by
    linarith only [mul_le_mul_of_nonneg_left hj hu.1]
  have h3 := pow_le_pow_left₀ (mul_pos h1 h0).le h2 2
  have h4 : C*(1-m)≤m*(V-C) := by linarith only [hj]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h1)
  linarith only [h3,mul_le_mul_of_nonneg_left h (sq_nonneg C),
    mul_le_mul_of_nonneg_left h4 (show 0≤D*C*m by positivity)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
