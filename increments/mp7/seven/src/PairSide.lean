import PairRates
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p q : Bias} {t : Tab} {w : ℝ} {S : Batch} {b : Bool}

lemma probSet_patch (h : ∀ d ∈ S, q d=p d) (b : Bool) :
    probSet q b S=probSet p b S :=
  Finset.prod_congr rfl fun d hd => by rw [h d hd]

lemma probSet_nn (p : Bias) (b : Bool) (L : Batch) : 0 ≤ probSet p b L :=
  Finset.prod_nonneg fun _ _ => prob_nonneg _ _

namespace Layout
variable (s : Layout p t)

lemma first_trigger (h : Least p t (value 7) w) {x : Roll} (hx : Wins t p s.b x) :
    Idents s.b s.A x ∧ raw s.helper s.b (vertices s.pairsAll) x=1 := by
  refine ⟨fun d hd => (fixed_mem.mp hd).2.1 x hx,?_⟩
  have hu : vertices s.pairsAll=fringeSet p t (!s.b) ∪ vertices (freeSet p t) := by
    rw [pairsAll,vertices_union,s.pared]
  rw [hu]
  exact off_selected' (L:=s.leftOver) (fun _ hi => vertex_trigger h s.matchF hx hi)

lemma front_split (h : Least p t (value 7) w) :
    winMass t s.b p ≤ probSet p s.b s.A * avg p (raw s.helper s.b (vertices s.pairsAll)) := by
  have hu : Uses s.leftOver (raw s.helper s.b (vertices s.pairsAll)) := mask_scope _ _ _ _
  rw [←stamp_avg,←(stamp_read _ _).indep hu s.old_disjoint]
  apply avg_support_le
  intro x hx
  rcases le_or_gt (win t s.b x) 0 with hw|hw
  · exact hw.trans (mul_nonneg (stamp_valid _ _ _).1 (raw_nn _ _ _ _))
  obtain ⟨h1,h2⟩ := s.first_trigger h (x:=x) ⟨hx,hw⟩
  rw [stamp_one h1,h2,one_mul]
  exact win_unit _ _ _

theorem front (h : Least p t (value 7) w) :
    winMass t s.b p ≤ winMass s.finalTable s.b s.reduced := by
  apply le_trans (s.front_split h)
  apply le_trans _ (front_wins s.reduced s.newGraph s.b)
  have he : probSet s.reduced s.b s.newGraph =
      probSet s.reduced s.b s.A * probSet s.reduced s.b s.pairsAll :=
    Finset.prod_union (s.new_disjoint h)
  rw [he,probSet_patch s.reduced_old]
  exact mul_le_mul_of_nonneg_left (s.helper_bound h s.b (Finset.Subset.refl _))
    (probSet_nn _ _ _)

lemma second_trigger (h : Least p t (value 7) w) {x : Roll} (hx : Wins t p (!s.b) x) :
    Idents (!s.b) s.B x ∧ Meets (!s.b) (s.A ∪ freeSet p t) (s.X ∪ vertices (freeSet p t)) x := by
  refine ⟨fun d hd => (fixed_mem.mp hd).2.1 x hx,?_⟩
  have he : Meets (!s.b) (fixedSet p t (!(!s.b)) ∪ freeSet p t)
      (fringeSet p t (!(!s.b)) ∪ vertices (freeSet p t)) x :=
    fun _ hi => vertex_trigger h s.matchF hx hi
  rw [Bool.not_not] at he
  exact he

lemma test_lower (h : Least p t (value 7) w) {J : Batch} (hj : J ⊆ freeSet p t) :
    probSet p (!s.b) (s.B ∪ J) ≤ probSet s.reduced (!s.b) (s.P ∪ J) := by
  have hh : s.P ∪ J ⊆ s.pairsAll := Finset.union_subset_union (Finset.Subset.refl _) hj
  apply le_trans _ (s.helper_bound h (!s.b) hh)
  apply ident_le_raw
  intro x hx
  apply on_selected hx
  intro i hi a ha hia
  rcases Finset.mem_union.mp ha with hb|hf
  · exact Finset.mem_union_left _ hb
  apply Finset.mem_union_right
  rw [vertices_union] at hi
  rcases Finset.mem_union.mp hi with hp|hj'
  · exact False.elim (Finset.disjoint_left.mp s.disjoint hp (vertex_set hf hia))
  · obtain ⟨e,he,hie⟩ := in_vertices.mp hj'
    have hae := s.matchF.inter hf (hj he) hia hie
    exact hae.symm ▸ he

end Layout
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
