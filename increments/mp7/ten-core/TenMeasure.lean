import TenCore
import NineFloor

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenCore
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Sparse
open HallSparse SignedPair Information EightFive
noncomputable section

def Reads (f : Profile 7) (E : Finset Axis) :=
  On E (fun i u => f i (fun d => u d.val))

variable {f : Profile 7} {E : Finset Axis} {c : ℝ}

lemma on_binary (hf : ∀ i, Measurable (f i)) (he : Reads f E) (hc : Covers E) :
    ∃ (p : Bias) (t : Tab), Admissible t ∧ live p⊆E ∧
      min (probAllHeads f) (probAllTails f) ≤ min (headPoly p t) (tailPoly p t) := by
  let q : Global 7 := fun i u => f i (fun d => u d.val)
  have hq (i) : Measurable (q i) :=
    (hf i).comp (measurable_pi_lambda _ fun d => measurable_pi_apply d.val)
  have hv : Visible q := by
    intro i x y h
    exact congrArg (f i) (funext fun d => h d.val d.property)
  obtain ⟨p,t,ht,hp,h1,h2⟩ := Sparse.dominate hq hv he hc
  exact ⟨p,t,ht,hp,min_le_min h1 h2⟩

/-- Complete a set missing a vertex to a cover by using a star. Removing the
leaf and the centre then costs at least one of the original edges if any. -/
lemma uncovered (hf : ∀ i, Measurable (f i)) (he : Reads f E) (h9 : E.card≤9)
    (hc : ¬Covers E) (hw : IsGreatest (groupPairsValues 2) c) :
    min (probAllHeads f) (probAllTails f) ≤ c := by
  classical
  unfold Sparse.Covers at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hij,hj⟩ : ∃ j, i≠j ∧ (E.filter fun d => j∉d.val).card≤8 := by
    rcases E.eq_empty_or_nonempty with h|⟨d,hd⟩
    · obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨j,hj.symm,by simp [h]⟩
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<d.val.card by rw [d.property];decide)
    refine ⟨j,fun h => hi d hd (h.symm ▸ hj),?_⟩
    have hsub : (E.filter fun a => j∉a.val)⊆E.erase d := by
      intro x hx
      obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun e => hm (e.symm ▸ hj),hx⟩
    have hb := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hd] at hb
    omega
  let D := E ∪ (Finset.univ.filter fun d : Axis => j∈d.val)
  have hD : Covers D := by
    intro x
    by_cases hx : x=j
    · subst x
      exact ⟨⟨{i,j},Finset.card_pair hij⟩,by simp [D],by simp⟩
    exact ⟨⟨{x,j},Finset.card_pair hx⟩,by simp [D],by simp⟩
  have hread : Reads f D := fun r x y h => he r x y fun d hd => h d (Finset.mem_union_left _ hd)
  obtain ⟨p,t,_,hp,hm⟩ := on_binary hf hread hD
  by_contra! hg
  have hg' : c<floorPay p t Finset.univ 0 0 := by
    simpa [floorPay,col,unanimous,headPoly,tailPoly,avg,face] using hg.trans_le hm
  have hh := OddKernel.hall (a:=(0:I)) (by decide : Odd 7) (by decide)
    (by simp) hw hg'
  have hsub : adjSet p Finset.univ i⊆{j} := by
    intro x hx
    obtain ⟨_,d,hd,hi',hx',hne⟩ := mem_adjSet.mp hx
    have hj' := (Finset.mem_filter.mp ((Finset.mem_union.mp (hp hd)).resolve_left
      (fun ha => hi d ha hi'))).2
    rw [die_pair_eq hi' hx' hne] at hj'
    exact Finset.mem_singleton.mpr ((Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hj').resolve_left hij.symm)).symm)
  have hdeg := hh.deg_pos (Finset.mem_univ i)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton];omega)
  obtain ⟨a,ha⟩ := LeafPeel.leaf_peel (k:=0) p t (Finset.mem_univ i) (Finset.mem_univ j)
    hij heq 0
  let S : Team := Finset.univ \ {i,j}
  have hS : S.card=5 := by
    rw [show S=Finset.univ \ {i,j} from rfl,Finset.card_sdiff_of_subset
      (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,Finset.card_pair hij]
  have hb : liveIn p S⊆E.filter (fun d => j∉d.val) := by
    intro d hd
    obtain ⟨hl,hd'⟩ := Finset.mem_filter.mp hd
    have hn : j∉d.val := fun h => (Finset.mem_sdiff.mp (hd' h)).2 (by simp)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp (hp hl)).resolve_right
      (fun h => hn (Finset.mem_filter.mp h).2),hn⟩
  exact (five_sparse (k:=1) p t hS ((Finset.card_le_card hb).trans hj) a hw).not_gt
    (hg'.trans_le ha)

theorem covered_of_improvement (hf : ∀ i, Measurable (f i)) (he : Reads f E)
    (h9 : E.card≤9) (hw : IsGreatest (groupPairsValues 2) c)
    (hg : c<min (probAllHeads f) (probAllTails f)) : Covers E := by
  by_contra h
  exact hg.not_ge (uncovered hf he h9 h hw)

/-- An optimal measurable profile that improves the benchmark needs at
least ten dice in any pointwise set of inputs for all its response maps. -/
theorem measurable_ten (hf : ∀ i, Measurable (f i)) (he : Reads f E)
    (hopt : value 7≤min (probAllHeads f) (probAllTails f))
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7)) :
    10≤E.card := by
  by_contra! h
  obtain ⟨w,hw,_,_⟩ := threshold_interval
  have hv := (seven_lower hw.1).lt_of_ne (fun e => hne (e ▸ hw))
  have hc := covered_of_improvement hf he (by omega) hw (hv.trans_le hopt)
  obtain ⟨q,u,hu,hq,hm⟩ := on_binary hf he hc
  obtain ⟨p,t,b,ht⟩ := least_exists
  have h10 := (ten ht hne).2
  have hle := Finset.card_le_card hq
  exact (ht.minimal q (by omega) u hu).not_ge (hopt.trans hm)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenCore
