import HalfJoint
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Tilt
noncomputable section
variable {x y a b u v D L q w p r : ℝ}

def factor (u : ℝ) := (1/8)/u
def extra (r : ℝ) := if r≤4/25 then 41/50-4*r else 27/250

lemma extra_nn (r : ℝ) : 0≤extra r := by unfold extra; split <;> linarith

lemma bonus (hr : 1/40≤r) : 17/1000≤extra r*r := by
  unfold extra
  split
  · next hu =>
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu),hr]
  linarith

lemma small_bonus (hr : r≤1/40) : 7/10≤extra r := by
  rw [extra,if_pos (by linarith only [hr] : r≤4/25)]
  linarith only [hr]

structure Range (u : ℝ) : Prop where
  lo : cap<u
  hi : u≤4/27

lemma Range.bounds (h : Range u) : factor u ∈ Set.Icc (27/32:ℝ) 1 := by
  have h0 := cap_pos.trans h.lo
  exact ⟨(le_div_iff₀ h0).mpr (by linarith only [h.hi]),
    (div_le_one h0).mpr (cap_eighth.trans h.lo.le)⟩

lemma Range.fee (h : Range u) : discount u∈Set.Icc (0:ℝ) (9/50) := by
  change 8/7*(1-factor u)∈_
  constructor <;> linarith only [h.bounds.1,h.bounds.2]

structure Leg (a u p w : ℝ) : Prop where
  unit : p∈Set.Icc (0:ℝ) 1
  tilt : p*(1+discount u*F p) ≤ w
  simple : p+(1-factor u)*(1-p)≤w
  quad : 1-8*a*factor u*(1-p)^2≤w

lemma Leg.nn (h : Leg a u p w) (hu : Range u) : 0≤w := by
  have hh := mul_nonneg (sub_nonneg.mpr hu.bounds.2) (sub_nonneg.mpr h.unit.2)
  linarith only [hh,h.simple,h.unit.1]

lemma leg (h : Sep x y a b) (hl : x≤y)
    (hL : L∈Set.Icc (0:ℝ) x) (hD : 0<D) (hd : D≤(1-x)^2)
    (hu : Range (L*D)) (hq : q∈Set.Icc (0:ℝ) 1)
    (hc : L*v≤1/8) (hg : x≤1/8+(1-q)*(1-y)) (hv : v≤q) :
    Leg a (L*D) (1-q) (1-adj D v q) := by
  have he := cap_pos.trans hu.lo
  have h1 := Real.sqrt_pos.mpr hD
  have h2 : Real.sqrt D≤1-x := Real.sqrt_le_iff.mpr
    ⟨sub_nonneg.mpr (h.hx.2.trans h.ha),hd⟩
  have hr : L*Real.sqrt D*q ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hL.2 h2 h1.le h.hx.1) hq.1).trans
      (h.leg_cost hl hq hg)
  have h3 : v/D≤factor (L*D) := by
    unfold factor
    rw [div_le_div_iff₀ hD he]
    linarith only [mul_le_mul_of_nonneg_right hc hD.le]
  have h4 : q/Real.sqrt D≤factor (L*D) := by
    unfold factor
    rw [div_le_div_iff₀ h1 he]
    linarith only [mul_le_mul_of_nonneg_right hr h1.le,
      congrArg (fun z => q*L*z) (Real.sq_sqrt hD.le)]
  have h5 := (min_le_right (1:ℝ) _).trans (max_le h3 h4)
  refine ⟨⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩,
    leg_lift h hl hL hD hd hu.lo hq hc hg hv,?_,?_⟩
  · unfold adj
    linarith only [mul_le_mul_of_nonneg_left h5 hq.1]
  have hh : D≤1 := hd.trans (pow_le_one₀ (sub_nonneg.mpr (h.hx.2.trans h.ha))
    (sub_le_self _ h.hx.1))
  have hz : D≤Real.sqrt D := Real.le_sqrt_of_sq_le
    (by linarith only [mul_le_of_le_one_right hD.le hh])
  have ht := max_le (div_le_div_of_nonneg_right hv hD.le)
    (div_le_div_of_nonneg_left hq.1 hD hz)
  have ha : q/D ≤ 8*a*factor (L*D)*q := by
    unfold factor
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ hD he]
    linarith only [mul_le_mul_of_nonneg_right (hL.2.trans h.hx.2) (mul_nonneg hD.le hq.1)]
  unfold adj
  linarith only [mul_le_mul_of_nonneg_left ((min_le_right (1:ℝ) _).trans (ht.trans ha)) hq.1]

lemma third_power (hp : p∈Set.Icc (0:ℝ) 1) (ha : a≤p^3) : 8*a*(1-p)≤27/32 := by
  have h0 := hp.1
  have he := mul_nonneg (sq_nonneg (4*p-3)) (show 0≤16*p^2+8*p+3 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp.2)]

lemma Leg.tail (h : Leg a u p w) (hu : Range u) (ha : a≤1/2)
    (h3 : a≤p^3) (hr : 1-p≤r) :
    p*(1+discount u*F p+extra r*(1-p))≤w := by
  have hp := sub_nonneg.mpr h.unit.2
  have hh : discount u+extra r ≤ 1-8*a*factor u*(1-p) := by
    unfold extra
    split
    · have hx : 8*a*factor u≤4 := by
        have ht := mul_le_mul_of_nonneg_right ha
          (show 0≤factor u by linarith only [hu.bounds.1])
        linarith only [ht,hu.bounds.2]
      linarith only [hr,hu.fee.2,mul_le_mul_of_nonneg_right hx hp]
    have hx := mul_le_mul_of_nonneg_right (third_power h.unit h3)
      (show 0≤factor u by linarith only [hu.bounds.1])
    change 8/7*(1-factor u)+27/250≤_
    linarith only [hx,hu.bounds.1]
  linarith only [h.quad,mul_le_mul_of_nonneg_right hh hp,
    mul_le_mul_of_nonneg_left (F_simple h.unit) hu.fee.1,
    mul_nonneg (extra_nn r) (sq_nonneg (1-p))]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
