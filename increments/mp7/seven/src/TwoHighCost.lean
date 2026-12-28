import TwoHighForm
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

lemma endpoints {A C E : ℝ} (hD : 0<D) (hu : 0<h) (hz : z∈Set.Icc (0:ℝ) h) (he : E≤1)
    (hc : (A-8*D*z)*(C-z)*E≤9*D*(1-z)^2) :
    (A-8*D*0)*(C-0)*E≤9*D*(1-0)^2 ∨ (A-8*D*h)*(C-h)*E≤9*D*(1-h)^2 := by
  by_contra! hn
  have hh : 0 ≤ (9-8*E)*D*z*(h-z) := mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith only [he]) hD.le) hz.1) (sub_nonneg.mpr hz.2)
  rcases hz.1.eq_or_lt with h0|h0
  · rw [←h0] at hc
    exact hn.1.not_ge hc
  linarith only [mul_nonneg hu.le hh,mul_le_mul_of_nonneg_left hc hu.le,
    mul_lt_mul_of_pos_left hn.2 h0,mul_le_mul_of_nonneg_left hn.1.le (sub_nonneg.mpr hz.2)]

lemma System.extreme (H : System x y s z l m n) :
    ∃ q, (q=0 ∨ q=x*s) ∧ Limit x y s q m n := by
  have hh := endpoints H.range.positive (mul_pos H.range.hx.1 H.range.hs.1) H.hz
    (mul_le_one₀ H.hm.2 H.hn.1.le H.hn.2)
    (A:=3*denom x y s+5*meanNum x y s) (C:=3-(x+y)*s) H.cap
  exact hh.elim (fun h => ⟨0,.inl rfl,h⟩) (fun h => ⟨x*s,.inr rfl,h⟩)

lemma System.jpos (H : System x y s z l m n) : 0<J x y s := by
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (hv.trans_eq H.hw) (sq_nonneg _)) H.hn.1.le

lemma Range.front_pos (h : Range x y s) : 0<front x y s := by
  have hz := mul_pos h.hx.1 h.hy.1
  apply mul_pos hz
  apply mul_pos hz
  unfold theta
  have hh := mul_lt_mul_of_pos_right
    (show x+y-1<1 by linarith only [h.hx.2,h.hy.2]) h.hs.1
  linarith only [hh,h.hs.2]

lemma System.obstruction (H : System x y s z l m n) :
    619*denom x y s < 1000*gain x y s*(m*n) := by
  have ht : 128*value 7^2*denom x y s =
      gain x y s*(m*n)*(16*l^2*(1-l)^2) := by
    rw [sq]
    calc
      _ = 128*((denom x y s*value 7)*value 7) := by ring
      _ = 128*((front x y s*m*l^2)*(J x y s*n*(1-l)^2)) := by
        rw [H.hv];conv_lhs => arg 2;arg 2;rw [H.hw]
      _ = _ := by unfold gain;ring
  have hd : 619/1000 < 128*value 7^2 := lt_trans (by norm_num) necessary_product
  have hu : 16*l^2*(1-l)^2≤1 := by
    have hh : l*(1-l)≤1/4 := by linarith only [sq_nonneg (2*l-1)]
    linarith only [pow_le_pow_left₀ (mul_nonneg H.hl.1 (sub_nonneg.mpr H.hl.2)) hh 2]
  have hp : 0 < gain x y s*(m*n) :=
    mul_pos (mul_pos (mul_pos (by norm_num) H.range.front_pos) H.jpos)
      (mul_pos H.hm.1 H.hn.1)
  linarith only [ht,mul_lt_mul_of_pos_right hd H.range.positive,
    mul_le_of_le_one_right hp.le hu]

lemma System.reduce (H : System x y s z l m n) :
    ∃ q, q<1 ∧ Limit x y s q m n ∧
      slopeX x y s*9*(1-q)^2≤(goal x-slopeY x y s)*price x y s q ∧
      denom x y s*slopeY x y s*denom x y s*9*(1-q)^2≤
        (goal x*denom x y s-slopeX x y s)*price x y s q := by
  obtain ⟨q,hq,ht⟩ := H.extreme
  have hl : q<1 := by
    rcases hq with hh|hh
    · rw [hh];exact zero_lt_one
    rw [hh];exact (mul_le_of_le_one_right H.range.hx.1.le H.range.hs.2).trans_lt H.range.hx.2
  have hv := H.obstruction
  rcases choose H.range hq with he|he|he
  · have hg := mul_pos (mul_pos (by norm_num : (0:ℝ)<8) H.range.front_pos) H.jpos
    have hh := mul_le_of_le_one_right hg.le (mul_le_one₀ H.hm.2 H.hn.1.le H.hn.2)
    change gain x y s*(m*n)≤gain x y s at hh
    linarith only [hh,he,hv]
  · unfold Limit at ht
    have hn := mul_le_mul_of_nonneg_right he (mul_pos H.hm.1 H.hn.1).le
    linarith only [hn,ht,mul_lt_mul_of_pos_right hv (pow_pos (sub_pos.mpr hl) 2)]
  exact ⟨q,hl,ht,he⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
