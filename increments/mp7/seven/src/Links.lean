import CapGuard
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Matched (F : Batch) := ∀ d ∈ F, ∀ e ∈ F, d≠e → Disjoint d.val e.val
def vertices (F : Batch) : Team := F.biUnion fun a => a.val
variable {F P : Batch} {d e : Axis} {i : Player} {Y : Team}

lemma in_vertices : i ∈ vertices F ↔ ∃ d ∈ F, i ∈ d.val := Finset.mem_biUnion

lemma vertex_set (hd : d ∈ F) : d.val ⊆ vertices F :=
  fun _ hi => in_vertices.mpr ⟨d,hd,hi⟩

lemma vertices_union (F P : Batch) : vertices (F ∪ P)=vertices F ∪ vertices P := by
  ext k
  simp only [in_vertices,Finset.mem_union]
  constructor
  · rintro ⟨a,hf|hp,ha⟩
    · exact .inl ⟨a,hf,ha⟩
    · exact .inr ⟨a,hp,ha⟩
  · rintro (⟨a,hf,ha⟩|⟨a,hp,ha⟩)
    · exact ⟨a,.inl hf,ha⟩
    · exact ⟨a,.inr hp,ha⟩

lemma vertices_insert (d : Axis) (F : Batch) : vertices (insert d F)=d.val ∪ vertices F := by
  ext i
  simp [vertices]

lemma vert_le (F : Batch) : (vertices F).card ≤ 2*F.card := by
  induction F using Finset.induction_on with
  | empty => simp [vertices]
  | @insert d F hd ih =>
    rw [vertices_insert,Finset.card_insert_of_notMem hd]
    have hu := Finset.card_union_le d.val (vertices F)
    rw [d.property] at hu
    omega

lemma Matched.subset (h : Matched F) (hs : P ⊆ F) : Matched P :=
  fun _ hd _ he => h _ (hs hd) _ (hs he)

lemma Matched.inter (h : Matched F) (hd : d ∈ F) (he : e ∈ F)
    (hi : i ∈ d.val) (hj : i ∈ e.val) : d=e :=
  Classical.byContradiction fun hn => Finset.disjoint_left.mp (h d hd e he hn) hi hj

lemma disjoint_batch (h : Disjoint (vertices F) (vertices P)) : Disjoint F P := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<a.val.card by rw [a.property];decide)
  exact Finset.disjoint_left.mp h (vertex_set ha hj) (vertex_set hb hj)

lemma Matched.union (h : Matched F) (h' : Matched P)
    (hd : Disjoint (vertices F) (vertices P)) : Matched (F ∪ P) := by
  intro d hh e he hne
  rcases Finset.mem_union.mp hh with h1|h1 <;> rcases Finset.mem_union.mp he with h2|h2
  · exact h _ h1 _ h2 hne
  · exact hd.mono (vertex_set h1) (vertex_set h2)
  · exact hd.symm.mono (vertex_set h1) (vertex_set h2)
  · exact h' _ h1 _ h2 hne

lemma matched_one (d : Axis) : Matched {d} := by
  intro a ha e he hne
  exact False.elim (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp he).symm))

lemma first_sep (hd : d ∉ F) (h : Matched (insert d F)) : Disjoint d.val (vertices F) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨e,he,hie⟩ := in_vertices.mp hj
  have he' := h.inter (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he) hi hie
  exact hd (he'.symm ▸ he)

lemma Matched.count (h : Matched F) : (vertices F).card=2*F.card := by
  induction F using Finset.induction_on with
  | empty => simp [vertices]
  | @insert d F hd ih =>
    rw [vertices_insert,Finset.card_union_of_disjoint (first_sep hd h),d.property,
      Finset.card_insert_of_notMem hd,ih (h.subset (Finset.subset_insert _ _))]
    omega

lemma Matched.nodes (h : Matched F) (g : Player → ℝ) :
    ∏ i ∈ vertices F, g i = ∏ a ∈ F, ∏ i ∈ a.val, g i := by
  induction F using Finset.induction_on with
  | empty => simp [vertices]
  | @insert d F hd ih =>
    rw [vertices_insert,Finset.prod_union (first_sep hd h),Finset.prod_insert hd,
      ih (h.subset (Finset.subset_insert _ _))]

theorem matchable (n : ℕ) (Y : Team) (hc : Y.card=2*n) :
    ∃ P, Matched P ∧ vertices P=Y := by
  induction n generalizing Y with
  | zero =>
    have he := Finset.card_eq_zero.mp (show Y.card=0 by omega)
    exact ⟨∅,by simp [Matched],by simp [vertices,he]⟩
  | succ n ih =>
    obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp (show 1<Y.card by omega)
    let d := spoke i j
    have he : d.val={i,j} := by simp [d,spoke,hn]
    have h0 : d.val ⊆ Y := by rw [he];simp [Finset.insert_subset_iff,hi,hj]
    obtain ⟨P,hP,hY⟩ := ih (Y \ d.val) (by rw [Finset.card_sdiff_of_subset h0,d.property];omega)
    have hh : vertices ({d} : Batch) = d.val := by simp [vertices]
    have hd : Disjoint (vertices ({d}:Batch)) (vertices P) := by
      rw [hh,hY]
      exact Finset.disjoint_left.mpr fun _ hm hg => (Finset.mem_sdiff.mp hg).2 hm
    exact ⟨_,(matched_one d).union hP hd,by
      rw [vertices_union,hh,hY,Finset.union_sdiff_of_subset h0]⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
