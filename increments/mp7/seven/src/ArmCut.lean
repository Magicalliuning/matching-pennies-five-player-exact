import ArmEvent

/-! Seven-player inequality on three signals with disjoint outer
edges. The residual five-player responses may use every remaining
signal and the new common choice does not displace an old bit. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {b : Bool} {r : Arms} {w : ℝ}

lemma prob_live {d : Axis} (hd : d ∈ live p) (b : Bool) : prob (p d) b ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hx,hy⟩ := mem_live.mp hd
  cases b
  · exact ⟨sub_pos.mpr hy,sub_lt_self _ hx⟩
  · exact ⟨hx,hy⟩

namespace Arms
variable (s : Arms)
def major (u v w : Bool) : ℝ := if u && v && w then 1 else 0
def minor (u v w : Bool) : ℝ := if v && (u || w) then 0 else 1

def need (s : Arms) (b : Bool) (z : Roll) := z s.d=b ∧ z s.e=b ∧ z s.f=b
def spill (s : Arms) (b : Bool) (z : Roll) :=
  z s.e=b ∧ (z s.d=b ∨ z s.f=b)
open Classical in
def rebate (s : Arms) (t : Tab) (p : Bias) (b : Bool) :=
  avg p (fun z => if s.spill b z then win t (!b) z else 0)

open Classical in
lemma major_on (z : Roll) (b : Bool) :
    major (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) =
      if s.need b z then 1 else 0 := by
  cases b <;> cases h1 : z s.d <;> cases h2 : z s.e <;> cases h3 : z s.f <;>
    simp [major,dye,need,h1,h2,h3]

open Classical in
lemma minor_on (z : Roll) (b : Bool) :
    minor (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) =
      if s.spill b z then 0 else 1 := by
  cases b <;> cases h1 : z s.d <;> cases h2 : z s.e <;> cases h3 : z s.f <;>
    simp [minor,dye,spill,h1,h2,h3]

lemma first_cap (h : ∀ z, Wins t p b z → s.need b z) :
    winMass t b p ≤ prob (p s.e) b * prob (p s.f) b *
      (prob (p s.d) b * s.meanCol t p b b b) := by
  classical
  refine le_trans ?_ (le_of_eq ?_) (b:=avg p (fun z =>
    major (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) * raw t b s.e.valᶜ z))
  · apply avg_support_le
    intro z hz
    rw [s.major_on]
    split
    · rw [one_mul]; exact win_le_raw _ _ _ _
    · next hn => rw [zero_mul];exact le_of_not_gt (fun hw => hn (h z ⟨hz,hw⟩))
  · rw [s.mask]
    have hd : dye b true=b := by cases b <;> rfl
    simp only [major,law3,bern,Bool.and_true,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,hd,zero_mul,one_mul,mul_zero,zero_add]
    ring

def baseline (x y z A B C D : ℝ) :=
  (1-y)*((1-x)*(1-z)*A+(1-x)*z*B+x*(1-z)*C+x*z*D)+y*(1-x)*(1-z)*A

lemma second_cap (t : Tab) (p : Bias) (b : Bool) :
    winMass t (!b) p - s.rebate t p b ≤
      baseline (prob (p s.d) b) (prob (p s.e) b) (prob (p s.f) b)
        (s.meanCol t p (!b) (!b) (!b)) (s.meanCol t p (!b) (!b) b)
        (s.meanCol t p (!b) b (!b)) (s.meanCol t p (!b) b b) := by
  classical
  refine le_trans ?_ (le_of_eq ?_) (b:=avg p (fun z =>
    minor (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) * raw t (!b) s.e.valᶜ z))
  · unfold winMass rebate
    rw [←avg_sub]
    apply avg_mono
    intro z
    rw [s.minor_on]
    split
    · simp
    · rw [sub_zero,one_mul];exact win_le_raw _ _ _ _
  · rw [s.mask]
    have hd : dye b true=b := by cases b <;> rfl
    have hf : dye b false=(!b) := by cases b <;> rfl
    simp only [minor,law3,bern,Bool.true_and,Bool.false_and,Bool.or_true,Bool.true_or,
      Bool.false_or,Bool.false_eq_true,↓reduceIte,hd,hf,zero_mul,one_mul,mul_zero,zero_add]
    unfold baseline
    ring

lemma improvement {x y z A B C D : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hz : z ≤ 1)
    (hxz : x ≤ z) (hs : B+C ≤ A+D) (hm : B ≤ A) :
    baseline x y z A B C D + x*y*(1-z)*D ≤ (1-y*z)*linear D A x := by
  have hu : 0 ≤ (1-y)*x*(1-z) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) hx) (sub_nonneg.mpr hz)
  have hv : 0 ≤ (1-y)*(z-x) := mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxz)
  unfold baseline linear
  linarith only [mul_le_mul_of_nonneg_left hs hu,mul_le_mul_of_nonneg_left hm hv]

lemma swap_bound (h : Least p t (value 7) w) (hn : ∀ z, Wins t p b z → s.need b z) :
    (1-prob (p s.e) b*prob (p s.f) b)*
      linear (s.meanCol t p (!b) b b) (s.meanCol t p (!b) (!b) (!b)) (prob (p s.d) b) ≤ value 7 := by
  let a : I := ⟨prob (p s.d) b,prob_range _ _⟩
  let X := MixAway s.e (s.fixRows t (!b) (!b)) (s.fixRows t b b) p a
  have h1 : value 7 ≤ (prob (p s.e) b * prob (p s.f) b)* X b := by
    have hh : winMass t b p = value 7 := by cases b;exact h.balancedT;exact h.balancedH
    rw [←hh]
    refine (s.first_cap hn).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a.property.2)
      (avg_nonneg (fun _ => raw_nn _ _ _ _) _))
  have ha : 0 < X b := by
    by_contra! hh
    have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
    exact not_le.mpr hv (h1.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) hh))
  change (1-prob (p s.e) b * prob (p s.f) b)*X (!b) ≤ value 7
  exact pair_trade_strict ha (MixAway.nn _ _ _ _ _ _)
    (pair_trade (s.same_except t (!b) (!b) b b) p a b) h1

theorem lower_rebate (h : Least p t (value 7) w) (hn : ∀ z, Wins t p b z → s.need b z)
    (hxz : prob (p s.d) b ≤ prob (p s.f) b) :
    prob (p s.d) b * prob (p s.e) b * (1-prob (p s.f) b) *
      s.meanCol t p (!b) b b ≤ s.rebate t p b := by
  have hu := s.second_cap t p b
  have hh : winMass t (!b) p = value 7 := by cases b;exact h.balancedH;exact h.balancedT
  rw [hh] at hu
  have hg := improvement (prob_nonneg _ _) (prob_range (p s.e) b).2 (prob_range _ _).2
    hxz (s.super_col h.admissible p (!b) b) (s.mean_top h.admissible p (!b) (!b) b)
  linarith only [hu,hg,s.swap_bound h hn]

end Arms
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
