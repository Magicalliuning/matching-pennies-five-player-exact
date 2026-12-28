import PetalAgain
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {b : Bool} {i : Player} {S : Team} {F G : Kernel}
  {s x y c d a u v : ℝ}

lemma Range.drop_pos (h : Range s x y) : 0 < rateDrop s x y := by
  have h1 := mul_pos (sub_pos.mpr h.p.2) (show (0:ℝ)<1 from zero_lt_one)
  have h2 := mul_nonneg (mul_nonneg h.p.1.le (sub_nonneg.mpr h.q.2.le))
    (sub_nonneg.mpr h.hs.2.le)
  unfold rateDrop
  linarith only [h1,h2]

lemma Range.pay_eq (h : Range s x y) :
    Petal.price (s*y) (adjusted s x y) = ((s*x)*(s*y)*(1-s*y))/rateDrop s x y := by
  have ha := h.away_pos
  have hy := h.hy.1
  have he : Petal.low (s*y) (adjusted s x y)=rateDrop s x y/away s x y := by
    unfold Petal.low adjusted
    field_simp
    unfold rateDrop away
    ring
  rw [Petal.price,he]
  have hd := h.drop_pos
  unfold adjusted
  field_simp

lemma Setup.restrict (H : Setup p t i S b F G s x y) :
    Petal.Restricted p t i S b G x (Petal.price (s*y) (adjusted s x y)) := by
  have h0 := H.range
  have he := h0.pay_eq
  rw [he]
  refine ⟨H.adm,H.out,H.four,H.snd,binary_unit H.gb,H.pos,H.second,?_,?_⟩
  · intro j hj
    have hx := H.drop j hj
    apply le_trans _ (show back t p b S+
        ((s*x)*(s*y)*(1-s*y))/rateDrop s x y*back t p b S =
        (1+((s*x)*(s*y)*(1-s*y))/rateDrop s x y)*back t p b S by ring).le
    rw [←sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ h0.drop_pos,mul_comm]
    exact hx
  exact div_nonneg (mul_nonneg (mul_pos h0.p.1 h0.q.1).le
    (sub_nonneg.mpr h0.q.2.le)) h0.drop_pos.le

lemma petal_pos (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    0 < Petal.gain u v := by
  have hh : 0 < triB u := mul_pos (pow_pos (sub_pos.mpr hu.2) 2) (by linarith [hu.1])
  have ha : triB u ≤ Petal.tail u v := by
    unfold triB Petal.tail
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv.2))
      (show 0 ≤ 3-u*(v+2) by
        linarith only [mul_le_mul_of_nonneg_left (show v+2 ≤ 3 by linarith [hv.2]) hu.1.le,hu.2])]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hv.1) (pow_pos hu.1 3)) (hh.trans_le ha)

lemma guard_rise (h : Range s x y) (hd : d≤c) :
    guard s x y 2 d*(1-c*x) ≤ guard s x y 2 c*(1-d*x) := by
  let K := 2*s*x*y*(1-y)*(1-x)/W s x y
  have he (a : ℝ) : guard s x y 2 a =
      (1-a*x)*(1+2*(1-y))+a*K := by unfold guard K;ring
  have hk : 0 ≤ K := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.hs.1.le)
      h.hx.1.le) h.hy.1.le) (sub_nonneg.mpr h.hy.2)) (sub_nonneg.mpr h.hx.2)) h.wpos.le
  rw [he,he]
  linarith only [mul_le_mul_of_nonneg_right hd hk]

lemma Setup.transfer_up (H : Setup p t i S b F G s x y) (ht : Transfer s x y d)
    (hd : d∈Set.Icc (0:ℝ) (1/2)) (hc : c∈Set.Icc (0:ℝ) (1/2))
    (he : d≤c) (hg : 0<Petal.gain (s*y) (adjusted s x y)) :
    Transfer s x y c := by
  have h0 := H.range
  have hr : (1-c*adjusted s x y)*(1-d*x) ≤ (1-d*adjusted s x y)*(1-c*x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h0.rise)]
  unfold Transfer at *
  apply le_of_mul_le_mul_right _ (Petal.cp hd h0.hx.2)
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos H.gain_pos h0.factor).le,
    mul_le_mul_of_nonneg_right ht (Petal.cp hc h0.hx.2).le,
    mul_le_mul_of_nonneg_left (guard_rise h0 he) hg.le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
