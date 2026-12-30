import TeamExcess

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open OddConnected
noncomputable section
variable {n k : ℕ} {p : Die n → I} {S : Finset (Fin n)}
  {t : Table n} {w : ℝ} {a : I} {i j x : Fin n}

def NeighboursHigh (p : Die n → I) (S : Finset (Fin n)) :=
  ∀ i∈S, (adjSet p S i).card=2 → ∃ j∈S, Adj p i j ∧ 3≤(adjSet p S j).card

lemma no_triangle_component (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a)
    (hi : i∈S) (hj : j∈S) (hx : x∈S) (hxi : Adj p i x) (hxj : Adj p j x) (hij : i≠j)
    (h1 : adjSet p S i={x,j}) (h2 : adjSet p S j={x,i}) (hd : (adjSet p S x).card=2) :
    False := by
  let A : Finset (Fin n) := {i,j,x}
  have hA : A⊆S := Finset.insert_subset hi (Finset.insert_subset hj
    (Finset.singleton_subset_iff.mpr hx))
  have h3 : A.card=3 := by
    unfold A
    rw [Finset.card_insert_of_notMem (by simp [hij,hxi.ne]),Finset.card_pair hxj.ne]
  have hu := Finset.sdiff_union_of_subset hA
  have hS := TriMatch.witness_card_ge_five ho hn p t hs a hw hg
  let r := (S.card-3)/2
  have hp : 0<r := by unfold r;omega
  have he : (S \ A).card=2*r := by
    rw [Finset.card_sdiff_of_subset hA,h3]
    obtain ⟨m,hm⟩ := ho
    unfold r
    omega
  have hh : w<floorPay p t ((S \ A) ∪ A) k a := by rwa [hu]
  have hdj : Disjoint (S \ A) A := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have h5 : 5≤A.card := (even_comp_reduces ho hn p t hdj
    (triangle_closed hi hj hx hxi hxj hij h1 h2 hd) hp he (by rw [hu];exact hs) a hw hh).1
  omega

theorem lower_if_not_high (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hd : DenseOn p S) (hh : ¬NeighboursHigh p S) :
    ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)), U.card=S.card ∧
      (liveIn q U).card < (liveIn p S).card ∧ floorPay p t S k a ≤ floorPay q u U k a := by
  unfold NeighboursHigh at hh
  push Not at hh
  obtain ⟨i,hi,di,ha⟩ := hh
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(adjSet p S i).card by omega)
  obtain ⟨hj,hij⟩ := mem_adjSet.mp hj
  have two (x) (hx : x∈S) (h : Adj p i x) : (adjSet p S x).card=2 := by
    have := hd x hx
    have := ha x hx h
    omega
  obtain ⟨x,hx,hxj,hxi,h1⟩ := companion hi hj hij di
  obtain ⟨y,hy,hyi,hyj,h2⟩ := companion hj hi hij.symm (two j hj hij)
  have hxy : x≠y := by
    rintro rfl
    exact no_triangle_component ho hn hs hw hg hi hj hx hxi hyj hij.ne h1 h2 (two _ hx hxi)
  obtain ⟨q,u,U,hc,hl,hH,hT⟩ := shorten t hd hi hj hij hx hy hxi hyj h1 h2 hxj hyi hxy
  exact ⟨q,u,U,hc,hl,min_le_min (mul_le_mul_of_nonneg_left hH (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT (pow_nonneg (sub_nonneg.mpr a.property.2) k))⟩

/-- At least one incidence from each degree-two vertex ends at a
higher-degree vertex. Degree sums alone then force the stated density. -/
theorem density (hd : DenseOn p S) (hh : NeighboursHigh p S) :
    9*S.card ≤ 8*(liveIn p S).card := by
  let H := S.filter fun i => 3≤(adjSet p S i).card
  have hs : H⊆S := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_add_card_eq_card hs
  have low (i) (hi : i∈S \ H) : (adjSet p S i).card=2 := by
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    have hl := hd i hi
    have hu : ¬3≤(adjSet p S i).card := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    omega
  have hsub : S \ H ⊆ H.biUnion (adjSet p S) := by
    intro i hi
    obtain ⟨j,hj,hij,hj'⟩ := hh _ (Finset.mem_sdiff.mp hi).1 (low _ hi)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩,
      mem_adjSet.mpr ⟨(Finset.mem_sdiff.mp hi).1,hij.symm⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ _i ∈ H, (3:ℕ) ≤ ∑ i ∈ H, (adjSet p S i).card :=
    Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
  rw [Finset.sum_const,smul_eq_mul] at h2
  have h3 : (∑ i ∈ S \ H, (adjSet p S i).card) + ∑ i ∈ H, (adjSet p S i).card =
      2*(liveIn p S).card := (Finset.sum_sdiff hs).trans (sum_deg_eq_two_edges p S)
  rw [Finset.sum_congr rfl low,Finset.sum_const,smul_eq_mul] at h3
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
