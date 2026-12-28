import Pair
/-! An active pin and a restricted deviation at another pair.
If clamping a second coordinate everywhere is better than clamping it
only at the first two players, some player outside that pair must be
decisive on a full-success configuration of the indicated colour. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {v w : ℝ} {d e : Axis}
abbrev Roll := Outcome 7

def restrictClamp (t : Tab) (d e : Axis) (a : Bool) : Tab :=
  fun i => if i ∈ e.val then clamped t d a i else t i

def output (t : Tab) (i : Fin 7) (z : Roll) := t i (fun j => z j.val)
def win (t : Tab) (b : Bool) (z : Roll) := ∏ i, face b (output t i z)
def winMass (t : Tab) (b : Bool) (p : Bias) := avg p (win t b)

lemma win_nonneg (t : Tab) (b : Bool) (p : Bias) : 0 ≤ winMass t b p :=
  avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) p

lemma output_clamp (t : Tab) (i : Fin 7) (d : Axis) (a : Bool) (z : Roll) :
    output (clamped t d a) i z = output t i (Function.update z d a) := by
  unfold output clamped
  congr 1
  funext j
  by_cases he : j.val = d <;> simp [he]

lemma output_restrict (t : Tab) (i : Fin 7) (d e : Axis) (a : Bool) (z : Roll) :
    output (restrictClamp t d e a) i z =
    if i ∈ e.val then output (clamped t d a) i z else output t i z := by
  by_cases he : i ∈ e.val <;> simp [output,restrictClamp,he]

lemma output_unchanged (t : Tab) (i : Fin 7) (hi : i ∉ d.val) (a : Bool) (z : Roll) :
    output (clamped t d a) i z = output t i z := by
  rw [output_clamp]
  unfold output
  congr 1
  funext j
  have he : j.val ≠ d := fun hh => hi (hh ▸ j.property)
  exact Function.update_of_ne he _ _

lemma restrict_outside (t : Tab) (d e : Axis) (b : Bool) :
    Outside e t (restrictClamp t d e b) := by
  intro i hi
  simp [restrictClamp,hi]

lemma mono_output (ht : Admissible t) (i : Fin 7) {x y : Roll} (h : x ≤ y) :
    output t i x ≤ output t i y :=
  ht.1 i (fun j => h j.val)

lemma other_le (ht : Admissible t) (d e : Axis) (a : Bool) (q : Bias) :
    winMass (clamped t d a) (!a) q ≤ winMass (restrictClamp t d e a) (!a) q := by
  unfold winMass avg
  apply Finset.sum_le_sum
  intro z _
  refine mul_le_mul_of_nonneg_left ?_ (mass_good q z)
  refine Finset.prod_le_prod (fun _ _ => (face_range _ _).1) fun i _ => ?_
  rw [output_restrict]
  split
  · exact le_rfl
  · rw [output_clamp]
    cases a
    · change (output t i (Function.update z d false):ℝ) ≤ (output t i z:ℝ)
      apply mono_output ht
      intro j
      by_cases he : j=d
      · subst j; simp
      · simp [he]
    · change 1 - (output t i (Function.update z d true):ℝ) ≤ 1 - (output t i z:ℝ)
      apply sub_le_sub_left
      apply mono_output ht
      intro j
      by_cases he : j=d
      · subst j; simp
      · simp [he]

lemma dual_clamp (t : Tab) (w : ℝ) (p : Bias) (d : Axis) (a : Bool) :
    dual (clamped t d a) w p = dual t w (pin p d a) := by
  have h := (clamped_blind t d a).fixed p a
  have h' := (clamped_agrees t d a).pin_scores p
  unfold dual
  rw [← h.1,← h.2,h'.1,h'.2]

lemma dual_implies_win {q : Bias} {a : Bool} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h : dual u w q < dual t w q)
    (h' : winMass t (!a) q ≤ winMass u (!a) q) : winMass u a q < winMass t a q := by
  unfold dual linear at h
  cases a
  · change headPoly q t ≤ headPoly q u at h'
    change tailPoly q u < tailPoly q t
    by_contra! hn
    exact (not_le.mpr h) (add_le_add (mul_le_mul_of_nonneg_left h' hw.1.le)
      (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hw.2.le)))
  · change tailPoly q t ≤ tailPoly q u at h'
    change headPoly q u < headPoly q t
    by_contra! hn
    exact (not_le.mpr h) (add_le_add (mul_le_mul_of_nonneg_left hn hw.1.le)
      (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hw.2.le)))

theorem Least.restrict_strict (h : Least p t (value 7) w) (hd : d ∈ live p)
    (he : e ∈ live p) (hne : d ≠ e) (a : Bool) :
    winMass (restrictClamp t d e a) a (pin p e a) <
      winMass (clamped t d a) a (pin p e a) := by
  apply dual_implies_win h.weight _ (other_le h.admissible _ _ _ _)
  rw [dual_clamp]
  refine lt_of_le_of_lt (h.pair_pin (restrict_outside t d e a) a) ?_
  cases a
  · exact h.low he hd hne.symm
  · exact h.high he hd hne.symm

lemma win_atom {p : Bias} {a : Bool} (h : winMass u a p < winMass t a p) :
    ∃ z, 0 < mass p z ∧ win u a z < win t a z := by
  by_contra! hn
  apply (not_le.mpr h)
  unfold winMass avg
  apply Finset.sum_le_sum
  intro z _
  rcases (mass_good p z).eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (hn z hp) hp.le

lemma win_support {a : Bool} {z : Roll} (ht : Admissible t) (h : 0 < win t a z)
    (i : Fin 7) : output t i z = (if a then 1 else 0) := by
  have hn : face a (output t i z) ≠ 0 := fun he => h.ne'
    (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have hh : output t i z = 0 ∨ output t i z = 1 := ht.2 i _
  cases a <;> rcases hh with ha | ha <;> simp [face,ha] at hn ⊢

lemma adm_clamp (ht : Admissible t) (d : Axis) (a : Bool) : Admissible (clamped t d a) := by
  constructor
  · intro i x y hxy
    apply ht.1 i
    intro j
    by_cases h : j.val=d <;> simp [h,hxy j]
  · exact fun i _ => ht.2 i _

lemma changed_on_win {a : Bool} {z : Roll} (ht : Admissible t)
    (hh : win (restrictClamp t d e a) a z < win (clamped t d a) a z) :
    (∀ i, output t i (Function.update z d a) = if a then 1 else 0) ∧
    ∃ i ∈ d.val, i ∉ e.val ∧ output t i z ≠ output t i (Function.update z d a) := by
  constructor
  · intro i
    rw [← output_clamp]
    have h0 : 0 ≤ win (restrictClamp t d e a) a z :=
      Finset.prod_nonneg fun _ _ => (face_range _ _).1
    exact win_support (adm_clamp ht d a) (h0.trans_lt hh) i
  · by_contra! hn
    apply hh.ne
    apply Finset.prod_congr rfl
    intro i _
    rw [output_restrict]
    by_cases hi : i ∈ e.val
    · rw [if_pos hi]
    rw [if_neg hi]
    by_cases hd : i ∈ d.val
    · rw [output_clamp,hn i hd hi]
    · rw [output_unchanged t i hd]

lemma pin_unmass {z : Roll} {a : Bool} (he : e ∈ live p) (hz : 0 < mass (pin p e a) z) :
    0 < mass p z := by
  apply support.mpr
  intro j
  by_cases hj : j=e
  · subst j
    cases h : z e
    · exact sub_pos.mpr (mem_live.mp he).2
    · exact (mem_live.mp he).1
  · simpa only [pin,Function.update_of_ne hj] using support.mp hz j

theorem Least.pivot (h : Least p t (value 7) w) (hd : d ∈ live p)
    (he : e ∈ live p) (hne : d ≠ e) (a : Bool) :
    ∃ z : Roll, 0 < mass p z ∧ z e = a ∧ z d ≠ a ∧
      (∀ i, output t i (Function.update z d a) = if a then 1 else 0) ∧
      ∃ i ∈ d.val, i ∉ e.val ∧ output t i z ≠ output t i (Function.update z d a) := by
  obtain ⟨z,hz,hw⟩ := win_atom (h.restrict_strict hd he hne a)
  obtain ⟨ha,ix⟩ := changed_on_win h.admissible hw
  have hne' : z d ≠ a := by
    intro heq
    obtain ⟨i,_,_,hi⟩ := ix
    rw [← heq,Function.update_eq_self] at hi
    exact hi rfl
  exact ⟨z,pin_unmass he hz,support_pin_eq hz,hne',ha,ix⟩

def Pivots (p : Bias) (t : Tab) : Prop :=
  ∀ d ∈ live p, ∀ e ∈ live p, d ≠ e → ∀ a : Bool,
    ∃ z : Roll, 0 < mass p z ∧ z e = a ∧ z d ≠ a ∧
      (∀ i, output t i (Function.update z d a) = if a then 1 else 0) ∧
      ∃ i ∈ d.val, i ∉ e.val ∧ output t i z ≠ output t i (Function.update z d a)

theorem Least.pivots (h : Least p t (value 7) w) : Pivots p t :=
  fun _ hd _ he hne a => h.pivot hd he hne a

theorem seven_pivot_iff {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (h : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), PairTest p t v w → Pivots p t →
        6191442904430897288 / (10:ℝ)^19 < 128*v^2 →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  constructor
  · exact fun hall p t v w hc _ _ => (seven_pair_iff hr h).mp hall p t v w hc
  · intro hall
    obtain ⟨q,u,w,hq⟩ := least_exists
    apply (seven_iff hr h).mpr
    intro f hf
    exact (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans
      (hall q u _ w hq.pair_test hq.pivots necessary_product)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
