import HarmonicZone
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {x y s h k τ q j l m n c : ℝ}

lemma below (hx : Band x) (hy : Band y) : 28175/100000 ≤ 1-x*y*(3-x-y) := by
  have hu : 0≤(13/20-x)*y*(3-x-13/20-y) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hy.open01.1.le)
      (by linarith only [hx.2,hy.2])
  have hv : 0≤(13/20-y)*(3-13/20-13/20-y) :=
    mul_nonneg (sub_nonneg.mpr hy.2) (by linarith only [hy.2])
  linarith only [hu,hv]

lemma box (hx : Band x) (hy : Band y)
    (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (hh : h ∈ Set.Icc (19/20:ℝ) 1) (hk : k ∈ Set.Icc (19/20:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) (1/20)) (R : Rebalance.Restrictions x y s h k τ)
    (hr : x*y*(1-s) ≤ OneHigh.massD x y s h k*q^2) :
    Zone x y s h k τ q := by
  let D := OneHigh.massD x y s h k
  let U := x+y-2*x*y
  have hx' : x ∈ Set.Icc (16/25:ℝ) (13/20) := hx
  have hy' : y ∈ Set.Icc (16/25:ℝ) (13/20) := hy
  have hab : x*y ∈ Set.Icc (4096/10000:ℝ) (4225/10000) := by
    constructor
    · linarith only [mul_le_mul hx'.1 hy'.1 (by norm_num) hx.open01.1.le]
    linarith only [mul_le_mul hx'.2 hy'.2 hy.open01.1.le (by norm_num)]
  have hxy : x*(1-y) ∈ Set.Icc (224/1000:ℝ) (234/1000) := by
    constructor
    · linarith only [mul_le_mul hx'.1 (sub_le_sub_left hy'.2 1) (by norm_num) hx.open01.1.le]
    linarith only [mul_le_mul hx'.2 (sub_le_sub_left hy'.1 1)
      (sub_nonneg.mpr hy.open01.2.le) (by norm_num)]
  have hyx : y*(1-x) ∈ Set.Icc (224/1000:ℝ) (234/1000) := by
    constructor
    · linarith only [mul_le_mul hy'.1 (sub_le_sub_left hx'.2 1) (by norm_num) hy.open01.1.le]
    linarith only [mul_le_mul hy'.2 (sub_le_sub_left hx'.1 1)
      (sub_nonneg.mpr hx.open01.2.le) (by norm_num)]
  have hu : U ∈ Set.Icc (448/1000:ℝ) (468/1000) := by
    unfold U; constructor <;> linarith only [hxy.1,hxy.2,hyx.1,hyx.2]
  have hu0 : 0<U := lt_of_lt_of_le (by norm_num) hu.1
  have hxy0 := (show (0:ℝ)<224/1000 by norm_num).trans_le hxy.1
  have hyx0 := (show (0:ℝ)<224/1000 by norm_num).trans_le hyx.1
  have hd : D≤x*y*(1-s)+U := by
    unfold D OneHigh.massD U
    linarith only [mul_le_of_le_one_right hxy0.le hh.2,mul_le_of_le_one_right hyx0.le hk.2]
  have h0 := mul_nonneg (mul_pos hx.open01.1 hy.open01.1).le (sub_nonneg.mpr hs.2)
  have hd' : 19/20*U≤D := by
    unfold D OneHigh.massD U
    linarith only [h0,mul_le_mul_of_nonneg_left hh.1 hxy0.le,mul_le_mul_of_nonneg_left hk.1 hyx0.le]
  have hD : 0<D := lt_of_lt_of_le (mul_pos (by norm_num) hu0) hd'
  have gap : x*y*(1-s)≤D*(1/20)^2 := hr.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) hD.le)
  have hd0 : D ≤ 47/100 := by linarith only [gap,hd,hu.2]
  have ht : 62/100≤τ := by
    have hf : 16/25*U ≤ x*y*(2-x-y) := by
      unfold U
      linarith only [mul_le_mul_of_nonneg_left hy'.1 hxy0.le,mul_le_mul_of_nonneg_left hx'.1 hyx0.le]
    have hu' : x*y*(2-x-y)≤TwoHigh.meanNum x y s := by
      unfold TwoHigh.meanNum theta
      linarith only [mul_nonneg h0 (show 0≤x+y-1 by linarith only [hx'.1,hy'.1])]
    apply le_of_mul_le_mul_left _ hD
    have he : D*τ=TwoHigh.meanNum x y s := R.balance
    linarith only [hd,hu.1,gap,hd0,hf,hu',he]
  have ht' : τ≤69/100 := by
    have hf : x*y*(2-x-y)≤13/20*U := by
      unfold U
      linarith only [mul_le_mul_of_nonneg_left hy'.2 hxy0.le,mul_le_mul_of_nonneg_left hx'.2 hyx0.le]
    have hu' : TwoHigh.meanNum x y s ≤ x*y*(2-x-y)+x*y*(1-s) := by
      unfold TwoHigh.meanNum theta
      linarith only [mul_nonneg h0 (show 0≤2-x-y by linarith only [hx'.2,hy'.2])]
    apply le_of_mul_le_mul_left _ hD
    have he : D*τ=TwoHigh.meanNum x y s := R.balance
    linarith only [he,hd',hu.1,gap,hf,hu']
  have ha := weight_pos hx.open01 hy.open01 R.interior.1
  have ha0 : 277/1000≤weight x y τ := by
    change 277/1000≤U*τ
    linarith only [mul_le_mul hu.1 ht (by norm_num) hu0.le]
  have ha1 : weight x y τ≤323/1000 := by
    change U*τ≤323/1000
    linarith only [mul_le_mul hu.2 ht' R.interior.1.le (by norm_num)]
  refine ⟨hh.1,hk.1,hq.2,⟨(le_div_iff₀ ha).mpr ?_,(div_le_iff₀ ha).mpr ?_⟩,?_,?_,?_⟩
  · unfold J dark span off
    linarith only [below hx hy,ha1,mul_nonneg h0 (show 0≤2-x-y by linarith only [hx'.2,hy'.2])]
  · have hl := mul_le_mul_of_nonneg_left (show 7/10≤2-x-y from by linarith only [hx'.2,hy'.2])
      (mul_pos (mul_pos hx.open01.1 hy.open01.1) hs.1).le
    unfold J dark span off
    linarith only [hl,hab.1,gap,hd0,ha0]
  · change D≤_
    linarith only [hd0,hxy.1]
  · change D*(1-τ)≤_
    linarith only [ha0,mul_le_mul hd0 (sub_le_sub_left ht 1)
      (sub_nonneg.mpr R.interior.2.le) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right
    (show y-x≤1/100 by linarith only [hx'.1,hy'.2]) R.interior.1.le,ht',ha0]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
