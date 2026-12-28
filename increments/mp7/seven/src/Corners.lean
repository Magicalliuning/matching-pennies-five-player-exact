import Critical
import Seven

/-! Two simultaneous pins for a seven-player optimum of least support.
The boundary of the two-dimensional box suffices. No differential
calculus or assumption of an attained optimum in the original problem. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open MeasureTheory
noncomputable section

abbrev Bias := Die 7 → I
abbrev Tab := Table 7
abbrev Axis := Die 7

def plus (t : Tab) (z : Outcome 7) := ∏ i, (t i (fun d => z d.1) : ℝ)
def minus (t : Tab) (z : Outcome 7) := ∏ i, (1 - (t i (fun d => z d.1) : ℝ))
def dual (t : Tab) (w : ℝ) (p : Bias) := linear (headPoly p t) (tailPoly p t) w

structure Least (p : Bias) (t : Tab) (v w : ℝ) : Prop where
  admissible : Admissible t
  balancedH : headPoly p t = v
  balancedT : tailPoly p t = v
  weight : w ∈ Set.Ioo (0 : ℝ) 1
  axis : ∀ d ∈ live p, ∀ b, dual t w (pin p d b) = v
  minimal : ∀ q : Bias, (live q).card < (live p).card → ∀ u : Tab,
    Admissible u → min (headPoly q u) (tailPoly q u) < v

theorem least_exists : ∃ (p : Bias) (t : Tab) (w : ℝ), Least p t (value 7) w := by
  classical
  have hv : 0 < value 7 := by
    have h : min ((1 - (1/3 : ℝ))^3 * (1/2)^2)
        ((3*(1/3)^2-2*(1/3)^3)*(1-1/2)^2) ≤ value 7 :=
      seven_lower ⟨1/3, by constructor <;> norm_num, 1/2, by constructor <;> norm_num, rfl⟩
    norm_num at h
    linarith
  let Good (k : ℕ) := ∃ (p : Bias) (t : Tab), Admissible t ∧
    score (p,t) = value 7 ∧ (live p).card = k
  have hex : ∃ k, Good k := by
    obtain ⟨⟨p,t⟩,ht,hs⟩ := (monotone_max (by decide : 2 ≤ 7)).1
    exact ⟨_,p,t,ht,hs,rfl⟩
  obtain ⟨p,t,ht,hs,hk⟩ := Nat.find_spec hex
  have hm (q : Bias) (u : Tab) : min (headPoly q u) (tailPoly q u) ≤ value 7 :=
    (value_attained 7).2 ⟨(q,u),rfl⟩
  have hmin (q : Bias) (hq : (live q).card < (live p).card)
      (u : Tab) (hu : Admissible u) : min (headPoly q u) (tailPoly q u) < value 7 := by
    refine lt_of_le_of_ne (hm q u) fun he => ?_
    rw [hk] at hq
    exact (Nat.find_min hex hq) ⟨q,u,hu,he,rfl⟩
  have hl : (live p).Nonempty := by
    by_contra hh
    obtain ⟨z,hz⟩ := pure_law (Finset.not_nonempty_iff_eq_empty.mp hh)
    have hpos : 0 < min (avg p (plus t)) (avg p (minus t)) := hv.trans_eq hs.symm
    rw [hz,hz] at hpos
    obtain ⟨hp,hq⟩ := lt_min_iff.mp hpos
    rcases ht.2 0 (fun d => z d.1) with h|h
    · exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h]; simp))
    · exact hq.ne' (Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h]; simp))
  obtain ⟨hh,hl',w,hw,haxis⟩ := active_weight p (plus t) (minus t) (value 7)
    (fun q => hm q t) hs.ge hl (fun _ hd b => hmin _ (pin_live hd b) _ ht)
  exact ⟨p,t,w,ht,hh,hl',hw,haxis,hmin⟩

variable {p : Bias} {t : Tab} {v w : ℝ} {d e : Axis}

lemma heads_mono (ht : Admissible t) : Monotone (fun q : Bias => headPoly q t) := by
  intro p q hpq
  change headPoly p t ≤ headPoly q t
  rw [← head_eq,← head_eq]
  have : IsProbabilityMeasure (diceLaw 7) := prob_law _
  have hi (r : Bias) : Integrable (fun u => ∏ i,
      (bprofile r t i (fun d => u d.val) : ℝ)) (diceLaw 7) := by
    apply unit_integrable
    · refine Finset.measurable_prod _ fun i _ => ?_
      exact measurable_subtype_coe.comp ((bprofile_meas r t i).comp
        (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))
    · intro u
      exact unit_prod fun i => (bprofile r t i (fun d => u d.val)).property
  refine integral_mono (hi p) (hi q) fun u => ?_
  refine Finset.prod_le_prod (fun i _ => (bprofile p t i (fun d => u d.val)).property.1)
    (fun i _ => ht.1 i ?_)
  intro f
  change (if u f.val ≤ p f.val then true else false) ≤
    (if u f.val ≤ q f.val then true else false)
  split
  · next h => rw [if_pos (h.trans (hpq f.val))]
  · exact Bool.false_le _

lemma Least.sides (h : Least p t v w) (hd : d ∈ live p) :
    headPoly (pin p d false) t < v ∧ v < headPoly (pin p d true) t := by
  have hbound (b : Bool) : headPoly (pin p d b) t ≠ v := by
    intro he
    have hh := h.axis d hd b
    unfold dual linear at hh
    rw [he] at hh
    have ha : tailPoly (pin p d b) t = v := by
      apply (mul_left_cancel₀ (sub_pos.mpr h.weight.2).ne' : (1-w)*_ = (1-w)*_ → _)
      linarith
    have hb := h.minimal _ (pin_live hd b) t h.admissible
    rw [he,ha,min_self] at hb
    exact lt_irrefl _ hb
  have h0 : pin p d false ≤ p := by
    intro a
    by_cases ha : a=d
    · subst a; simp [pin]
    · simp [pin,ha]
  have h1 : p ≤ pin p d true := by
    intro a
    by_cases ha : a=d
    · subst a; simp only [pin,Function.update_self,↓reduceIte]; exact (p d).property.2
    · simp [pin,ha]
  exact ⟨lt_of_le_of_ne ((heads_mono h.admissible h0).trans_eq h.balancedH) (hbound false),
    lt_of_le_of_ne (h.balancedH.ge.trans (heads_mono h.admissible h1)) (hbound true).symm⟩

lemma shift_fewer (q : Bias) (he : e ∈ live q) (b : Bool) (s : I) :
    (live (shift q e b s)).card ≤ (live q).card := by
  apply Finset.card_le_card
  intro i hi
  by_cases h : i = e
  · exact h.symm ▸ he
  · simpa only [mem_live,shift,Function.update_of_ne h] using hi

lemma pin_swap (p : Bias) (hne : d ≠ e) (a b : Bool) :
    pin (pin p d a) e b = pin (pin p e b) d a := by
  funext j
  by_cases h : j=d
  · subst j; simp [pin,hne]
  · by_cases h' : j=e
    · subst j; simp [pin,h]
    · simp [pin,h,h']

lemma dual_shift (q : Bias) (t : Tab) (w : ℝ) (d : Axis) (b : Bool) (s : I) :
    dual t w (shift q d b s) = (1-(s:ℝ))*dual t w q + (s:ℝ)*dual t w (pin q d b) := by
  change linear (avg (shift q d b s) (plus t)) (avg (shift q d b s) (minus t)) w =
    (1-(s:ℝ))*linear (avg q (plus t)) (avg q (minus t)) w +
      (s:ℝ)*linear (avg (pin q d b) (plus t)) (avg (pin q d b) (minus t)) w
  rw [shift_avg,shift_avg]
  unfold linear
  ring

lemma Least.boundary (h : Least p t v w) {q : Bias}
    (hq : (live q).card < (live p).card) (he : e ∈ live q) (b : Bool)
    (ha : dual t w q = v) (hc : v ≤ dual t w (pin q e b))
    (hcross : v ∈ Set.uIcc (headPoly q t) (headPoly (pin q e b) t)) : False := by
  have hx : ContinuousOn (fun s : ℝ =>
      (1-s)*headPoly q t + s*headPoly (pin q e b) t) (Set.Icc 0 1) := by fun_prop
  obtain ⟨s,hs,hs'⟩ := intermediate_value_uIcc (f := fun s : ℝ =>
      (1-s)*headPoly q t + s*headPoly (pin q e b) t)
      (a := 0) (b := 1) (by simpa [Set.uIcc_of_le zero_le_one] using hx)
      (show v ∈ Set.uIcc _ _ by simpa using hcross)
  let u : I := ⟨s,by simpa [Set.uIcc_of_le zero_le_one] using hs⟩
  have hH : headPoly (shift q e b u) t = v := (shift_avg q e b u (plus t)).trans hs'
  have hT : v ≤ tailPoly (shift q e b u) t := by
    have hl : v ≤ dual t w (shift q e b u) := by
      rw [dual_shift,ha]
      nlinarith only [mul_le_mul_of_nonneg_left hc u.property.1]
    unfold dual linear at hl
    rw [hH] at hl
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h.weight.2)
    linarith
  exact (not_lt.mpr (le_min hH.ge hT)) (h.minimal _ ((shift_fewer q he b u).trans_lt hq) t h.admissible)

theorem Least.cross (h : Least p t v w) (hd : d ∈ live p) (he : e ∈ live p)
    (hne : d ≠ e) : dual t w (pin (pin p d false) e true) < v := by
  by_contra! hn
  rcases le_total v (headPoly (pin (pin p d false) e true) t) with hle | hle
  · have hmem : e ∈ live (pin p d false) := by
      simpa only [mem_live,pin,Function.update_of_ne hne.symm] using he
    apply h.boundary (pin_live hd false) hmem true (h.axis d hd false) hn
    rw [Set.uIcc_of_le ((h.sides hd).1.le.trans hle)]
    exact ⟨(h.sides hd).1.le, hle⟩
  · rw [pin_swap p hne] at hn hle
    have hmem : d ∈ live (pin p e true) := by
      simpa only [mem_live,pin,Function.update_of_ne hne] using hd
    apply h.boundary (pin_live he true) hmem false (h.axis e he true) hn
    rw [Set.uIcc_of_ge (hle.trans (h.sides he).2.le)]
    exact ⟨hle, (h.sides he).2.le⟩

lemma dual_split (p : Bias) (t : Tab) (w : ℝ) (d : Axis) :
    dual t w p = (1-(p d:ℝ))*dual t w (pin p d false) +
      (p d:ℝ)*dual t w (pin p d true) :=
  avg_linear p d (plus t) (minus t) w

theorem Least.high (h : Least p t v w) (hd : d ∈ live p) (he : e ∈ live p)
    (hne : d ≠ e) : v < dual t w (pin (pin p d true) e true) := by
  have h0 := h.cross he hd hne.symm
  rw [pin_swap p hne.symm] at h0
  have h1 := h.axis d hd true
  rw [dual_split _ _ _ e] at h1
  have hp (b : Bool) : (pin p d b) e = p e := Function.update_of_ne hne.symm _ _
  rw [hp] at h1
  by_contra! hu
  nlinarith only [h1,mul_lt_mul_of_pos_left h0 (sub_pos.mpr (mem_live.mp he).2),
    mul_le_mul_of_nonneg_left hu (mem_live.mp he).1.le]

theorem Least.low (h : Least p t v w) (hd : d ∈ live p) (he : e ∈ live p)
    (hne : d ≠ e) : v < dual t w (pin (pin p d false) e false) := by
  have h0 := h.cross hd he hne
  have h1 := h.axis d hd false
  rw [dual_split _ _ _ e] at h1
  have hp (b : Bool) : (pin p d b) e = p e := Function.update_of_ne hne.symm _ _
  rw [hp] at h1
  by_contra! hu
  nlinarith only [h1,mul_lt_mul_of_pos_left h0 (mem_live.mp he).1,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (mem_live.mp he).2.le)]

def CornerTest (p : Bias) (t : Tab) (v w : ℝ) : Prop :=
  Admissible t ∧ headPoly p t = v ∧ tailPoly p t = v ∧ w ∈ Set.Ioo (0:ℝ) 1 ∧
  (∀ d ∈ live p, ∀ b, dual t w (pin p d b) = v) ∧
  (∀ d ∈ live p, headPoly (pin p d false) t < v ∧ v < headPoly (pin p d true) t) ∧
  ∀ d ∈ live p, ∀ e ∈ live p, d ≠ e →
    dual t w (pin (pin p d false) e true) < v ∧
    v < dual t w (pin (pin p d true) e true) ∧
    v < dual t w (pin (pin p d false) e false)

theorem Least.test (h : Least p t v w) : CornerTest p t v w :=
  ⟨h.admissible,h.balancedH,h.balancedT,h.weight,h.axis,fun _ hd => h.sides hd,
    fun _ hd _ he hne => ⟨h.cross hd he hne,h.high hd he hne,h.low hd he hne⟩⟩

theorem seven_corner_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), CornerTest p t v w →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  rw [polynomial_iff (n:=7) (by decide) (by decide) hr ((balance hr).mp h)]
  constructor
  · intro hall p t v w hc
    have hu := hall p t
    rw [hc.2.1,hc.2.2.1,min_self] at hu
    exact hu
  · intro hall p t
    obtain ⟨q,u,w,hq⟩ := least_exists
    exact ((value_attained 7).2 ⟨(p,t),rfl⟩).trans (hall q u _ w hq.test)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
