import SignalClass

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

structure Layout (p : Bias) (t : Tab) where
  b : Bool
  P : Batch
  pairs : Matched P
  pared : vertices P=fringeSet p t (!b)
  matchF : Matched (freeSet p t)
  nonempty : (freeSet p t).Nonempty

variable {p : Bias} {t : Tab} {w : ℝ}

theorem layout_exists (h : Least p t (value 7) w) (hm : Matched (freeSet p t))
    (hne : (freeSet p t).Nonempty) : Nonempty (Layout p t) := by
  have h0 : Disjoint (fringeSet p t true ∪ fringeSet p t false) (vertices (freeSet p t)) :=
    Finset.disjoint_union_left.mpr ⟨fringe_no_free _ _ _,fringe_no_free _ _ _⟩
  have he : (fringeSet p t true).card+(fringeSet p t false).card+2*(freeSet p t).card=7 := by
    have hh := congrArg Finset.card (all_people h true)
    change (fringeSet p t true ∪ fringeSet p t false ∪ vertices (freeSet p t)).card=7 at hh
    rwa [Finset.card_union_of_disjoint h0,Finset.card_union_of_disjoint
      (show Disjoint (fringeSet p t true) (fringeSet p t false) from fringe_disjoint h true),
      hm.count] at hh
  obtain ⟨b,n,hb⟩ : ∃ (b : Bool) (n : ℕ), (fringeSet p t (!b)).card=2*n := by
    rcases (show (fringeSet p t true).card=2*((fringeSet p t true).card/2) ∨
        (fringeSet p t false).card=2*((fringeSet p t false).card/2) by omega) with he|he
    · exact ⟨false,_,he⟩
    · exact ⟨true,_,he⟩
  obtain ⟨P,hP,hv⟩ := matchable n _ hb
  exact ⟨⟨b,P,hP,hv,hm,hne⟩⟩

namespace Layout
variable (s : Layout p t)
def A := fixedSet p t s.b
def B := fixedSet p t (!s.b)
def X := fringeSet p t s.b
def Y := fringeSet p t (!s.b)
def pairsAll := s.P ∪ freeSet p t
def leftOver := s.B ∪ freeSet p t
def newGraph := s.A ∪ s.pairsAll

lemma disjoint : Disjoint (vertices s.P) (vertices (freeSet p t)) := by
  rw [s.pared]
  exact fringe_no_free _ _ _

lemma all_matched : Matched s.pairsAll := s.pairs.union s.matchF s.disjoint
lemma old_disjoint : Disjoint s.A s.leftOver :=
  Finset.disjoint_union_right.mpr ⟨side_disjoint _ _ _,(free_disjoint _ _ _).symm⟩
lemma new_disjoint (h : Least p t (value 7) w) : Disjoint s.A s.pairsAll := by
  apply Finset.disjoint_union_right.mpr
  refine ⟨?_,(free_disjoint _ _ _).symm⟩
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<d.val.card by rw [d.property];decide)
  have hu : i ∈ fringeSet p t (!s.b) := by rw [←s.pared]; exact vertex_set hd' hi
  exact Finset.disjoint_left.mp (fringe_disjoint h s.b) (Finset.mem_sdiff.mpr
    ⟨vertex_set hd hi, (Finset.mem_sdiff.mp hu).2⟩) hu

lemma people (h : Least p t (value 7) w) :
    s.X ∪ s.Y ∪ vertices (freeSet p t) = Finset.univ := all_people h s.b

lemma coverB (h : Least p t (value 7) w) :
    vertices s.P ∪ vertices (freeSet p t) ⊆ vertices s.B := by
  rw [s.pared]
  exact Finset.union_subset (Finset.sdiff_subset) (m_covered h s.matchF _)

lemma fewer (h : Least p t (value 7) w) : s.newGraph.card < (live p).card := by
  have hc := (Finset.card_le_card (s.coverB h)).trans (vert_le _)
  rw [Finset.card_union_of_disjoint s.disjoint,s.pairs.count,s.matchF.count] at hc
  have hh : 0 < (freeSet p t).card := Finset.card_pos.mpr s.nonempty
  have h1 : (live p).card = s.A.card+s.B.card+(freeSet p t).card := by
    rw [signals p t s.b,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨(free_disjoint _ _ _).symm,(free_disjoint _ _ _).symm⟩),
      Finset.card_union_of_disjoint (side_disjoint p t s.b)]
    rfl
  have h2 : s.newGraph.card ≤ s.A.card+(s.P.card+(freeSet p t).card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  omega

lemma onP {i : Player} (hi : i ∈ vertices s.P) : i ∈ s.Y := by
  rwa [s.pared] at hi

end Layout
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
