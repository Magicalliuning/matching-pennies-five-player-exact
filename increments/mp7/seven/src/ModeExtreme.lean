import ModeSystem
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}
open TwoHigh (meanNum front slopeX slopeY goal gain)

lemma edge_ineq {A B C P Q q : ℝ} (hz : z∈Set.Ioo (0:ℝ) 1) (hq : q∈Set.Ico z 1)
    (ha : A≤P) (hb : Q≤B) (hm : 0≤M)
    (hc : (A-P*z)*(B-Q*z)*M ≤ C*(1-z)^2) :
    (A-P*0)*(B-Q*0)*M ≤ C*(1-0)^2 ∨ (A-P*q)*(B-Q*q)*M ≤ C*(1-q)^2 := by
  by_contra! hn
  have hp := hz.1.trans_le hq.1
  have h1 := mul_le_mul_of_nonneg_left hn.1.le (mul_nonneg (sub_nonneg.mpr hq.1)
    (mul_nonneg (sub_nonneg.mpr hz.2.le) (sub_nonneg.mpr hq.2.le)))
  have h2 := mul_lt_mul_of_pos_left hn.2 (mul_pos hz.1 (sub_pos.mpr hz.2))
  have h3 := mul_le_mul_of_nonneg_left hc (mul_pos hp (sub_pos.mpr hq.2)).le
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg hz.1.le (sub_nonneg.mpr hq.1)) hp.le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) hm)
  linarith only [h1,h2,h3,h4]

lemma Model.extreme (H : Model x y s h k z l m n) {q : ℝ} (hq : q∈Set.Ico z 1) :
    ∃ a, (a=0 ∨ a=q) ∧ Cost x y s h k a m n := by
  have h1 : 3*massD x y s h k + 5*meanNum x y s ≤ 8*massD x y s h k := by
    linarith only [H.den.2]
  have h2 : 3-h-k≤3-(x+y)*s := by linarith only [H.lo,H.lo']
  have he := edge_ineq H.hz hq h1 h2 (mul_pos H.hm.1 H.hn.1).le H.cap
  exact he.elim (fun h => ⟨0,.inl rfl,h⟩) (fun h => ⟨q,.inr rfl,h⟩)

def Cross (x y s h k z : ℝ) :=
  slopeX x y s*9*(1-z)^2≤(goal x-slopeY x y s)*levy x y s h k z ∧
  massD x y s h k*slopeY x y s*massD x y s h k*9*(1-z)^2≤
    (goal x*massD x y s h k-slopeX x y s)*levy x y s h k z

lemma Model.tangent (H : Model x y s h k z l m n) {q : ℝ}
    (hq : q<1) (hc : Cost x y s h k q m n) (he : Cross x y s h k q) :
    slopeX x y s*m+massD x y s h k*slopeY x y s*n ≤ goal x*massD x y s h k := by
  have hh := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr H.h0.hx.2))
    H.h0.front_pos
  have hu : slopeY x y s≤goal x := by
    apply mul_le_mul_of_nonneg_left _ H.h0.hx.1.le
    unfold J dark span
    linarith only [mul_le_mul_of_nonneg_left H.h0.order H.h0.hx.1.le,
      mul_pos (off_pos H.h0.hx H.h0.hy)
        (mul_pos (mul_pos H.h0.hx.1 H.h0.hy.1) H.h0.hs.1)]
  apply TwoHigh.upper (A:=slopeX x y s) (B:=slopeY x y s) (G:=levy x y s h k q)
    H.positive hh (mul_pos H.h0.hx.1 H.jpos) hu
    (mul_pos (by norm_num : (0:ℝ)<9) (pow_pos (sub_pos.mpr hq) 2)) H.hm H.hn
  · unfold Cost at hc
    linarith only [hc]
  · linarith only [he.1]
  linarith only [he.2]

theorem Model.exact (H : Model x y s h k z l m n) {q : ℝ}
    (hq : q<1) (hc : Cost x y s h k q m n) (ht : Cross x y s h k q)
    {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  let X := front x y s*m/massD x y s h k
  have hd := H.positive
  have hx : X∈Set.Icc (0:ℝ) 1 := by
    have h' := mul_pos H.h0.front_pos H.hm.1
    refine ⟨(div_pos h' hd).le,(div_le_one hd).mpr ?_⟩
    have hu : front x y s≤massD x y s h k :=
      (mul_le_mul_of_nonneg_left H.den.2.le (mul_pos H.h0.hx.1 H.h0.hy.1).le).trans
        (mul_le_of_le_one_left hd.le (mul_le_one₀ H.h0.hx.2.le H.h0.hy.1.le H.h0.hy.2.le))
    exact (mul_le_of_le_one_right H.h0.front_pos.le H.hm.2).trans hu
  have hf : massD x y s h k*X=front x y s*m := mul_div_cancel₀ _ hd.ne'
  have h1 : value 7 ≤ X*l^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [H.hv,←mul_assoc,hf]
  apply Porch.tangent_exact H.h0.hx.1 hx H.hl h1 _ hj he
  rw [H.hw]
  have hh := H.tangent hq hc ht
  unfold slopeX slopeY goal at hh
  have h2 : x*(J x y s*n)≤x*(1-x^2)-2*(1-x)*X := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh,hf,congrArg (fun a => x*a) hf]
  rw [←mul_assoc x]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
