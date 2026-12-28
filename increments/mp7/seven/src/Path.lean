import Votes
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

abbrev Grid := Bool → Bool → ℝ
def delta2 (A : Grid) := A false false * A true true - A false true * A true false
def joinAt (p : ℝ) (A B : Grid) : Grid := fun x y => bern p fun z => A x z * B z y
def rowGrid (s : Bool) (F : Rule) : Grid := fun x y => colour s (F x y)
def ordered (F : Rule) : Prop := ∀ x y u v, x ≤ u → y ≤ v → F x y ≤ F u v

lemma delta_join (p : ℝ) (A B : Grid) :
    delta2 (joinAt p A B) = p*(1-p)*delta2 A*delta2 B := by
  unfold delta2 joinAt bern
  ring

lemma delta_ordered {F : Rule} (h : ordered F) (s : Bool) :
    delta2 (rowGrid s F) ≤ 0 := by
  have h0 (y : Bool) : 0 ≤ colour s y := by cases y <;> cases s <;> norm_num [colour,flag]
  unfold delta2 rowGrid
  cases s
  · cases he : F true true
    · have he' (x y : Bool) : F x y = false := by
        have ha := h x y true true (Bool.le_true _) (Bool.le_true _)
        rw [he] at ha
        exact le_antisymm ha (Bool.false_le _)
      norm_num [he',colour,flag]
    · change _ * (1-flag true) - _ ≤ 0
      rw [show flag true=1 by rfl,sub_self,mul_zero]
      exact sub_nonpos.mpr (mul_nonneg (h0 _) (h0 _))
  · cases he : F false false
    · change flag false * _ - _ ≤ 0
      rw [show flag false=0 by rfl,zero_mul]
      exact sub_nonpos.mpr (mul_nonneg (h0 _) (h0 _))
    · have he' (x y : Bool) : F x y = true := by
        have ha := h false false x y (Bool.false_le _) (Bool.false_le _)
        rw [he] at ha
        exact le_antisymm (Bool.le_true _) ha
      norm_num [he',colour,flag]

def transfer (b c : ℝ) (F G H : Rule) (s : Bool) :=
  joinAt b (rowGrid s F) (joinAt c (rowGrid s G) (rowGrid s H))

lemma transfer_det {b c : ℝ} {F G H : Rule} (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hF : ordered F) (hG : ordered G) (hH : ordered H) (s : Bool) :
    delta2 (transfer b c F G H s) ≤ 0 := by
  rw [transfer,delta_join,delta_join]
  have h1 := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  have h2 := mul_nonneg hc.1 (sub_nonneg.mpr hc.2)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h1 (delta_ordered hF s))
    (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos h2 (delta_ordered hG s)) (delta_ordered hH s))

lemma transfer_entry (b c : ℝ) (F G H : Rule) (s x y : Bool) :
    transfer b c F G H s x y = bern b (fun u => bern c (fun v =>
      colour s (F x u) * colour s (G u v) * colour s (H v y))) := by
  unfold transfer joinAt rowGrid bern
  ring

lemma transfer_diag (a b c : ℝ) (F G H : Rule) (s : Bool) :
    mass3 a b c F G H s = bern a (fun u => transfer b c F G H s u u) := by
  unfold mass3 law3 event3
  simp only [transfer_entry]

lemma diagonal_bound {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) {M : Grid}
    (hd : delta2 M ≤ 0) :
    (bern a fun u => M u u)^2 ≤ bern a fun u => bern a fun v => (M u v)^2 := by
  have hq := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
  have h1 := mul_nonpos_of_nonneg_of_nonpos hq hd
  have h2 := mul_nonneg hq (sq_nonneg (M false true-M true false))
  unfold delta2 at h1
  unfold bern
  linarith only [h1,h2]

def opened (a b c : ℝ) (F G H : Rule) (s : Bool) :=
  bern a fun x => bern a fun y => (transfer b c F G H s x y)^2

theorem triangle_to_path {a b c : ℝ} {F G H : Rule}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hF : ordered F) (hG : ordered G) (hH : ordered H) (s : Bool) :
    (mass3 a b c F G H s)^2 ≤ opened a b c F G H s := by
  rw [transfer_diag]
  exact diagonal_bound ha (transfer_det hb hc hF hG hH s)

lemma dye_order (b u v : Bool) (hu : u ≤ v) :
    if b then dye b u ≤ dye b v else dye b v ≤ dye b u := by
  revert hu
  cases b <;> cases u <;> cases v <;> decide

lemma colour_respond {u v : I} {b : Bool}
    (h : if b then u ≤ v else v ≤ u) :
    decide (u = if b then 1 else 0) ≤ decide (v = if b then 1 else 0) := by
  cases b
  · change v ≤ u at h
    by_cases he : u=0
    · have hz : v=0 := le_antisymm (h.trans_eq he) v.property.1
      simp [he,hz]
    · simp [he]
  · change u ≤ v at h
    by_cases he : u=1
    · have hz : v=1 := le_antisymm v.property.2 (he.symm.le.trans h)
      simp [he,hz]
    · simp [he]

lemma Triangle.ordered_row (r : Triangle) {t : Tab} (ht : Admissible t) (b : Bool)
    (i : Player) (d e : Axis) (z : Roll) : ordered (r.row t b i d e z) := by
  intro x y u v hx hy
  unfold row
  apply colour_respond
  have h1 := dye_order b x u hx
  have h2 := dye_order b y v hy
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte] at h1 h2 ⊢
    apply mono_output ht
    intro j
    simp only [patch]
    split_ifs <;> first | exact le_rfl | exact h1 | exact h2
  · simp only [↓reduceIte] at h1 h2 ⊢
    apply mono_output ht
    intro j
    simp only [patch]
    split_ifs <;> first | exact le_rfl | exact h1 | exact h2

lemma prob_range (a : I) (b : Bool) : prob a b ∈ Set.Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
  · exact a.property

def Triangle.pathMoment (r : Triangle) (t : Tab) (p : Bias) (s : Bool) :=
  avg p (fun z => opened (p r.d) (p r.e) (p r.f)
    (r.rowI t true z) (r.rowJ t true z) (r.rowK t true z) s)

theorem Triangle.path_upper (r : Triangle) {t : Tab} (ht : Admissible t) (p : Bias)
    (s : Bool) :
    colSq t p r.team s ≤ r.pathMoment t p s := by
  unfold colSq ms pathMoment
  apply avg_mono
  intro z
  change (block t p (dye true s) r.team z)^2 ≤ _
  rw [r.evaluate ht p true s z]
  exact triangle_to_path (prob_range _ _) (prob_range _ _) (prob_range _ _)
    (r.ordered_row ht _ _ _ _ _) (r.ordered_row ht _ _ _ _ _) (r.ordered_row ht _ _ _ _ _) _

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
