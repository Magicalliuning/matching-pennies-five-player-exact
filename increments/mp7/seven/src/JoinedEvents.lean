import OneHighCore
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {S : Team}
  {F G L R : Kernel} {d e m n D K A X Y B q h k l c a u v : ℝ}

lemma two_thresholds (hd : 0≤d) (he : 0≤e) (hq : 0≤q)
    (hX : X∈Set.Icc (0:ℝ) q) (hY : Y∈Set.Icc (0:ℝ) q)
    (h1 : X≤e^2) (h2 : Y≤d^2) :
    (d*X+e*Y)^2 ≤ q*(d*(e+d))^2 := by
  have h0 := add_nonneg (mul_nonneg hd hX.1) (mul_nonneg he hY.1)
  have v1 : ((d+e)*d^2+0)^2≤d^2*(d*(e+d))^2 := by exact le_of_eq (by ring)
  have v2 : (d*d^2+e*d^2)^2≤d^2*(d*(e+d))^2 := by exact le_of_eq (by ring)
  have v3 : (d*e^2+e*d^2)^2≤e^2*(d*(e+d))^2 := by exact le_of_eq (by ring)
  rcases le_total q (d^2) with h|h
  · exact chord hq h (by simp) v1 h0 (by linarith only [mul_le_mul_of_nonneg_left hX.2 hd,mul_le_mul_of_nonneg_left hY.2 he])
  rcases le_total q (e^2) with h'|h'
  · exact chord h h' v2 v3 h0 (add_le_add (mul_le_mul_of_nonneg_left hX.2 hd)
      (mul_le_mul_of_nonneg_left h2 he))
  exact (pow_le_pow_left₀ h0 (add_le_add (mul_le_mul_of_nonneg_left h1 hd)
    (mul_le_mul_of_nonneg_left h2 he)) 2).trans
      (v3.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _)))

def sumW (d e : ℝ) (F G : Kernel) : Kernel := fun z => d*F z+e*G z

lemma sumW_mul (d e : ℝ) (F G D : Kernel) (p : Bias) :
    avg p (pair (sumW d e F G) D) =
    d*avg p (pair F D) + e*avg p (pair G D) := by
  have he (z : Roll) : pair (sumW d e F G) D z=d*pair F D z+e*pair G D z := by
    unfold pair sumW;ring
  rw [funext he,avg_law]

lemma amount (hf : ∀ z, F z∈Set.Icc (0:ℝ) 1) (hg : ∀ z, G z∈Set.Icc (0:ℝ) 1)
    (p : Bias) :
    avg p (pair F G)∈Set.Icc (0:ℝ) (avg p G) ∧ avg p (pair F G)≤avg p F := by
  refine ⟨⟨avg_nonneg (fun z => mul_nonneg (hf z).1 (hg z).1) p,?_⟩,?_⟩
  · exact avg_mono p (fun z => mul_le_of_le_one_left (hg z).1 (hf z).2)
  exact avg_mono p (fun z => mul_le_of_le_one_right (hf z).1 (hg z).2)

lemma sumW_bound (hd : 0≤d) (he : 0≤e) (hf : ∀ z, F z∈Set.Icc (0:ℝ) 1)
    (hg : ∀ z, G z∈Set.Icc (0:ℝ) 1) (h1 : avg p F=e^2) (h2 : avg p G=d^2) :
    Envelope p (sumW d e F G) ((d*(e+d))^2) := by
  intro D hD
  rw [sumW_mul]
  exact two_thresholds hd he (Soft.avg_unit p hD).1 (amount hf hD p).1 (amount hg hD p).1
    ((amount hf hD p).2.trans_eq h1) ((amount hg hD p).2.trans_eq h2)

lemma sqrt_interpolate (hd : 0≤d) (he : 0≤e) (hl : 0≤l) (ha : 0≤A)
    (ht : 0≤q) (hc : c∈Set.Icc (0:ℝ) 1)
    (h1 : A≤e*l) (h2 : d*A+e*(q^2*A)≤d*(e+d)*l) :
    (1+c*q)*A≤(e+c*d)*l := by
  have h0 : (1+q)*A≤(e+d)*l := by
    rcases le_or_gt (e*q) d with h|h
    · linarith only [h1,mul_le_mul_of_nonneg_right h1 ht,mul_le_mul_of_nonneg_right h hl]
    rcases hd.eq_or_lt with hd0|hd0
    · rw [←hd0] at h2 h ⊢
      have h3 : 0<e*q^2 := by
        have hq := pos_of_mul_pos_right h he
        have hh := pos_of_mul_pos_left h ht
        positivity
      have h4 : A≤0 := nonpos_of_mul_nonpos_right (by linarith only [h2]) h3
      rw [le_antisymm h4 ha,mul_zero,add_zero]
      exact mul_nonneg he hl
    apply le_of_mul_le_mul_left _ hd0
    linarith only [h2,mul_le_mul_of_nonneg_right h.le (mul_nonneg ht ha)]
  linarith only [mul_le_mul_of_nonneg_left h0 hc.1,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc.2)]



theorem join_bound (r : Triangle) (t : Tab) (p : Bias) (b : Bool)
    (hd : 0≤d) (he : 0≤e) (hf : ∀ z, F z∈Set.Icc (0:ℝ) 1)
    (hg : ∀ z, G z∈Set.Icc (0:ℝ) 1) (h1 : avg p F=e^2) (h2 : avg p G=d^2)
    (hf' : Uses (internal r.teamᶜ)ᶜ F) (hg' : Uses (internal r.teamᶜ)ᶜ G)
    (ht : 0≤q) (hc : c∈Set.Icc (0:ℝ) 1)
    (hr : Soft.pay t p b r.teamᶜ G=q^2*Soft.pay t p b r.teamᶜ F) :
    (1+c*q)*Soft.pay t p b r.teamᶜ F ≤ (e+c*d)*rest t p b r.team^2 := by
  have hs : Uses (internal r.teamᶜ)ᶜ (sumW d e F G) := by
    intro x y hx
    rw [sumW,sumW,hf' _ _ hx,hg' _ _ hx]
  have hp := TwoHigh.push (r:=r) (sumW_bound hd he hf hg h1 h2)
    (mul_nonneg hd (add_nonneg he hd)) hs t b
  have hw := simple_envelope p hf
  rw [h1] at hw
  apply sqrt_interpolate hd he (sq_nonneg _) (avg_nonneg
    (fun z => mul_nonneg (hf z).1 (raw_nn _ _ _ z)) _) ht hc (TwoHigh.push hw he hf' t b)
  unfold Soft.pay at hr
  rw [←hr]
  change d*avg p (pair F (raw t b r.teamᶜ))+e*avg p (pair G (raw t b r.teamᶜ))≤_
  rw [←sumW_mul d e F G (raw t b r.teamᶜ) p]
  exact hp


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
