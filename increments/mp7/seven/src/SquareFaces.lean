import SquarePins
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareEdges
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open SharedDice.Alternating
noncomputable section
variable (s : SquareEdges)
variable {p : Bias} {t : Tab} {b : Bool} {w : ℝ} {z : Roll}

def Forced (p : Bias) (t : Tab) (b : Bool) :=
  s.axes⊆live p ∧ ∀ d∈s.axes, Forces t p d b

lemma nn (t : Tab) (b : Bool) (z : Roll) : 0≤win t b z :=
  Finset.prod_nonneg fun _ _ => (face_range _ _).1

lemma full (ht : Admissible t) (hw : 0<win t b z) : win t b z=1 := by
  apply Finset.prod_eq_one
  intro i _
  rw [win_support ht hw]
  cases b <;> simp [face]

lemma unchanged_at {i : Player} {x y : Roll} (he : ∀ d : Axis, i∈d.val → x d=y d) :
    person t b i x=person t b i y := by
  have h0 : (fun d : SeenDie 7 i => x d.val)=(fun d => y d.val) := funext fun d => he _ d.property
  simp only [person,output,h0]

def Covered (b : Bool) (z : Roll) :=
  ∀ i∈s.a.val ∪ s.c.val, ∃ d∈s.axes, i∈d.val ∧ z d=(!b)

lemma first_off (z : Roll) (b k l : Bool) : s.Covered b (s.row z b false false k l) := by
  obtain ⟨ha,hc,_,_⟩ := s.inside z (sign b false) (sign b false) (sign b k) (sign b l)
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact ⟨s.a,by simp [axes],h,ha⟩
  exact ⟨s.c,by simp [axes],h,hc⟩

lemma second_off (z : Roll) (b i j : Bool) : s.Covered b (s.row z b i j false false) := by
  obtain ⟨_,_,hd,he⟩ := s.inside z (sign b i) (sign b j) (sign b false) (sign b false)
  intro a ha
  rw [s.same] at ha
  rcases Finset.mem_union.mp ha with h|h
  · exact ⟨s.d,by simp [axes],h,hd⟩
  exact ⟨s.e,by simp [axes],h,he⟩

lemma supported (h : Least p t (value 7) w) (H : s.Forced p t b)
    {x y : Roll} (hx : 0<mass p x) (hy : 0<mass p y)
    (hj : ∀ d∉s.axes, x d=y d) (hc : s.Covered b y) :
    win t (!b) x ≤ win t (!b) y := by
  rcases (nn t (!b) x).eq_or_lt with he|he
  · exact he.symm.trans_le (nn _ _ _)
  have hm : Wins t p (!b) y := by
    apply maximal h hy
    intro i
    by_cases hi : i∈s.a.val ∪ s.c.val
    · obtain ⟨d,hd,hi',hd'⟩ := hc i hi
      intro u hu
      have hh := H.2 d hd u (by simpa using hu)
      exact ⟨d,Finset.mem_filter.mpr ⟨H.1 hd,hi'⟩,hd',by simpa using hh⟩
    have h0 : person t (!b) i x=person t (!b) i y := by
      apply unchanged_at
      intro d hdi
      apply hj
      intro hd
      have hi' := hi
      rw [s.same] at hi'
      simp only [axes,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact hi (Finset.mem_union_left _ hdi)
      · exact hi (Finset.mem_union_right _ hdi)
      · exact hi' (Finset.mem_union_left _ hdi)
      exact hi' (Finset.mem_union_right _ hdi)
    exact observed_hit h.admissible hy (h0.symm.trans
      (Wins.person_one (show Wins t p (!b) x from ⟨hx,he⟩) h.admissible i))
  rw [full h.admissible hm.2]
  exact win_unit _ _ _

lemma flat (h : Least p t (value 7) w) (H : s.Forced p t b)
    (i j k l : Bool) (he : ∀ z, s.Covered b (s.row z b i j k l)) :
    s.column p b (win t (!b)) i j k l=s.column p b (win t (!b)) false false false false := by
  unfold column avg
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  have hi := s.support_row H.1 hz b i j k l
  have hj := s.support_row H.1 hz b false false false false
  have hx (d : Axis) (hd : d∉s.axes) : s.row z b i j k l d=s.row z b false false false false d := by
    unfold row
    rw [s.outside _ _ _ _ _ hd,s.outside _ _ _ _ _ hd]
  exact congrArg (fun v => mass p z*v) (le_antisymm
    (s.supported h H hi hj hx (s.first_off _ _ _ _))
    (s.supported h H hj hi (fun d hd => (hx d hd).symm) (he z)))

lemma positive_column (H : s.Forced p t b) (x y u v : ℝ) :
    quad x y u v (s.column p b (win t b)) =
      x*y*u*v*s.column p b (win t b) true true true true := by
  apply all_four
  intro i j k l he
  unfold column avg
  apply Finset.sum_eq_zero
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]
  have hw := s.support_row H.1 hz b i j k l
  have h0 : win t b (s.row z b i j k l)=0 := by
    by_contra hn
    have home := H.2
    have hf (d : Axis) (hd : d∈s.axes) : s.row z b i j k l d=b :=
      home d hd _ ⟨hw,lt_of_le_of_ne (nn _ _ _) (Ne.symm hn)⟩
    obtain ⟨ha,hc,hd,he'⟩ := s.inside z (sign b i) (sign b j) (sign b k) (sign b l)
    have hh : (!b)≠b := by cases b <;> decide
    unfold row at hf
    rcases he with rfl|rfl|rfl|rfl
    · exact hh (ha.symm.trans (hf _ (by simp [axes])))
    · exact hh (hc.symm.trans (hf _ (by simp [axes])))
    · exact hh (hd.symm.trans (hf _ (by simp [axes])))
    exact hh (he'.symm.trans (hf _ (by simp [axes])))
  change mass p z*win t b (s.row z b i j k l)=_
  rw [h0,mul_zero]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareEdges
