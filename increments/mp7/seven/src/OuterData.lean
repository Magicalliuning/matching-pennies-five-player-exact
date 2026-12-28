import OuterLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ q j l m n c : ℝ}

structure Data (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y s h k τ : ℝ) : Prop where
  state : OneHigh.State r t p b x y s h k
  hx : Band x
  hy : Band y
  rate : τ*a r t p b b=averageT r t p b
  base : Rebalance.Restrictions x y s h k τ
  low : 400*a r t p b (!b)≤a r t p b b

lemma Data.cost (D : Data r t p b x y s h k τ) :
    997/1000 ≤ s ∧
    ∃ c : ℝ, 0≤c ∧ c≤53/10000 ∧
      u r t p b (!b)+v r t p b (!b)=c*back t p b r.teamᶜ := by
  let B := back t p b r.teamᶜ
  let c := (u r t p b (!b)+v r t p b (!b))/(2*B)
  have hB : 0<B := D.state.base.bpos
  have hc : u r t p b (!b)+v r t p b (!b)=2*c*B := by unfold c;field_simp
  have ha := D.state.base.apos.trans D.state.above
  let q := Real.sqrt (a r t p b (!b)/a r t p b b)
  have hlow : 0≤a r t p b (!b) := by
    have g := mode r D.state.adm b (!b)
    exact avg_nonneg (fun z => mul_nonneg
      (mul_nonneg (g.gx.range z).1 (g.gy.range z).1) (raw_nn _ _ _ z)) _
  have hr : a r t p b (!b)=q^2*a r t p b b := by
    unfold q;rw [Real.sq_sqrt (div_nonneg hlow ha.le),div_mul_cancel₀ _ ha.ne']
  obtain ⟨hc0,hcost⟩ := Harmonic.low_cost D.state hr hc
  have hq : q^2≤1/400 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [hr,D.low]
  have hx := D.hx
  have hy := D.hy
  have h0 := mul_nonneg (mul_pos hx.open01.1 hy.open01.1).le
    (sub_nonneg.mpr D.state.base.range.2)
  have hxy := mul_pos hx.open01.1 (sub_pos.mpr hy.open01.2)
  have hyx := mul_pos hy.open01.1 (sub_pos.mpr hx.open01.2)
  have h1 : x*(1-y) ≤ 234/1000 := by
    linarith only [mul_le_mul hx.2 (sub_le_sub_left hy.1 1)
      (sub_nonneg.mpr hy.open01.2.le) (by norm_num)]
  have h2 : y*(1-x) ≤ 234/1000 := by
    linarith only [mul_le_mul hy.2 (sub_le_sub_left hx.1 1)
      (sub_nonneg.mpr hx.open01.2.le) (by norm_num)]
  have hu : 224/1000 ≤ x*(1-y) := by
    linarith only [mul_le_mul hx.1 (sub_le_sub_left hy.2 1) (by norm_num) hx.open01.1.le]
  have hf := D.state.positive.1.trans D.state.positive.2
  have h3 := mul_le_mul_of_nonneg_left hq hf.le
  unfold OneHigh.massD at hcost h3
  have h4 := mul_le_of_le_one_right hxy.le D.state.extreme.2.2.1
  have h5 := mul_le_of_le_one_right hyx.le D.state.extreme.2.2.2
  have h6 := mul_le_mul_of_nonneg_right hu hc0
  have h7 : x*y*(1-s) ≤ 118/100000 := by linarith only [hcost,h3,h4,h5,h1,h2,h6,hc0]
  refine ⟨?_,2*c,by positivity,?_,hc⟩
  · have h8 := mul_le_mul hx.1 hy.1 (by norm_num) hx.open01.1.le
    linarith only [h7,mul_le_mul_of_nonneg_right h8 (sub_nonneg.mpr D.state.base.range.2)]
  linarith only [hcost,h0,h3,h4,h5,h1,h2,h6]

lemma Data.input (D : Data r t p b x y s h k τ) :
    let z := prob (p r.e) b
    scale τ≤399*z ∧ z≤τ ∧
    16/25*(997/1000)≤τ*h+53/10000 ∧ 16/25*(997/1000)≤τ*k+53/10000 := by
  let z := prob (p r.e) b
  have hz : z∈Set.Icc (0:ℝ) 1 := prob_range _ _
  have hp := D.state.base.apos.trans D.state.above
  have he := D.rate
  unfold averageT Channel.gauge linear at he
  change τ*a r t p b b=z*a r t p b b+(1-z)*a r t p b (!b) at he
  have hz' : z≤τ := by
    have hlow : 0≤a r t p b (!b) := by
      have g := mode r D.state.adm b (!b)
      exact avg_nonneg (fun x => mul_nonneg
        (mul_nonneg (g.gx.range x).1 (g.gy.range x).1) (raw_nn _ _ _ x)) _
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,mul_nonneg (sub_nonneg.mpr hz.2) hlow]
  refine ⟨?_,hz',?_⟩
  · apply le_of_mul_le_mul_right _ hp
    change scale τ*a r t p b b ≤ 399*z*a r t p b b
    unfold scale
    linarith only [he,mul_le_mul_of_nonneg_left D.low (sub_nonneg.mpr hz.2)]
  obtain ⟨hs,c,hc0,hc,hc'⟩ := D.cost
  have S := D.state
  have hb := S.base.bpos
  have hh := (mul_pos D.hy.open01.1 S.base.range.1).trans S.extreme.1
  have hk := (mul_pos D.hx.open01.1 S.base.range.1).trans S.extreme.2.1
  have hu : 0≤u r t p b (!b) := avg_nonneg (fun w =>
    mul_nonneg ((mode r S.adm b (!b)).gx.range w).1 (raw_nn _ _ _ w)) _
  have hv : 0≤v r t p b (!b) := avg_nonneg (fun w =>
    mul_nonneg ((mode r S.adm b (!b)).gy.range w).1 (raw_nn _ _ _ w)) _
  have h1 := S.base.bright
  have h2 := S.base.dull
  unfold Channel.gauge linear at h1 h2
  rw [S.ha] at h1
  rw [S.hb] at h2
  unfold z at hz hz'
  constructor <;> apply le_of_mul_le_mul_right _ hb
  · linarith only [h1,hc',hv,mul_le_mul_of_nonneg_right hc hb.le,mul_nonneg hz.1 hu,
      mul_le_mul_of_nonneg_right (mul_le_mul D.hy.1 hs (by norm_num) D.hy.open01.1.le) hb.le,
      mul_le_mul_of_nonneg_right hz' (mul_pos hh hb).le]
  linarith only [h2,hc',hu,mul_le_mul_of_nonneg_right hc hb.le,mul_nonneg hz.1 hv,
    mul_le_mul_of_nonneg_right (mul_le_mul D.hx.1 hs (by norm_num) D.hx.open01.1.le) hb.le,
    mul_le_mul_of_nonneg_right hz' (mul_pos hk hb).le]

lemma Data.bounds (D : Data r t p b x y s h k τ) (ht : 665/1000<τ) :
    h≤upper y τ ∧ k≤upper x τ := by
  have ha : 0<scale τ := by unfold scale;linarith only [ht]
  obtain ⟨h1,h2,_⟩ := D.state.extreme
  have hs := D.state.base.range
  obtain ⟨h3,h4⟩ := D.state.bands
  constructor <;> rw [upper,le_div_iff₀ ha]
  · linarith only [mul_le_mul_of_nonneg_right D.input.1
      ((mul_pos D.hy.open01.1 hs.1).trans h1).le,h4,mul_le_of_le_one_right D.hy.open01.1.le hs.2]
  linarith only [mul_le_mul_of_nonneg_right D.input.1
    ((mul_pos D.hx.open01.1 hs.1).trans h2).le,h3,mul_le_of_le_one_right D.hx.open01.1.le hs.2]

lemma Data.major (D : Data r t p b x y s h k τ) :
    1000*(8*x*y*τ*J x y s)≤Outer.major x y τ := by
  have hp := mul_pos D.hx.open01.1 D.hy.open01.1
  have hu := mul_pos hp D.base.interior.1
  have h0 := mul_le_mul_of_nonneg_left D.cost.1 (mul_pos (mul_pos hp hu) (off_pos D.hx.open01 D.hy.open01)).le
  unfold J dark span off Outer.major at *
  linarith only [h0]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
