import TeamChain

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open OddConnected
noncomputable section
variable {n k : ℕ} {p : Die n → I} {S : Finset (Fin n)}
  {t : Table n} {w : ℝ} {a : I} {i j x : Fin n}

/-- If an improving residual team has just nine live edges, adjacent
degree-two vertices must have a common third neighbour. -/
theorem at_nine_neighbours (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (he : (liveIn p S).card=9)
    (hi : i∈S) (hj : j∈S) (hij : Adj p i j)
    (di : (adjSet p S i).card=2) (dj : (adjSet p S j).card=2) :
    ∃ x∈S, x≠i ∧ x≠j ∧ Adj p i x ∧ Adj p j x ∧
      adjSet p S i={x,j} ∧ adjSet p S j={x,i} := by
  obtain ⟨x,hx,hxj,hxi,h1⟩ := companion hi hj hij di
  obtain ⟨y,hy,hyi,hyj,h2⟩ := companion hj hi hij.symm dj
  by_cases h : x=y
  · subst y
    exact ⟨x,hx,hyi,hxj,hxi,hyj,h1,h2⟩
  have hd := (at_nine ho hn hs hw hg he).1
  obtain ⟨q,u,U,hc,hl,hH,hT⟩ := shorten t hd hi hj hij hx hy hxi hyj h1 h2 hxj hyi h
  have hu : floorPay p t S k a ≤ floorPay q u U k a :=
    min_le_min (mul_le_mul_of_nonneg_left hH (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  have h9 := (nine_floor ho hn (by omega) hw (hg.trans_le hu)).1
  omega

lemma triangle_closed (hi : i∈S) (hj : j∈S) (_hx : x∈S)
    (hxi : Adj p i x) (hxj : Adj p j x) (hij : i≠j)
    (h1 : adjSet p S i={x,j}) (h2 : adjSet p S j={x,i})
    (hd : (adjSet p S x).card=2) :
    ∀ r∈S \ {i,j,x}, ∀ z∈({i,j,x} : Finset (Fin n)), ¬Adj p r z := by
  have h3 : adjSet p S x={i,j} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hij,hd])
    exact Finset.insert_subset (mem_adjSet.mpr ⟨hi,hxi.symm⟩)
      (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hj,hxj.symm⟩))
  intro r hr z hz ha
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hr
  have ht : r∈adjSet p S z := mem_adjSet.mpr ⟨hr,ha.symm⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz hn
  rcases hz with rfl|rfl|rfl
  · rw [h1,Finset.mem_insert,Finset.mem_singleton] at ht
    tauto
  · rw [h2,Finset.mem_insert,Finset.mem_singleton] at ht
    tauto
  rw [h3,Finset.mem_insert,Finset.mem_singleton] at ht
  tauto

theorem degree_two_nine_impossible (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hS : S.card=9) (he : (liveIn p S).card=9)
    (hd : ∀ i∈S,(adjSet p S i).card=2) : False := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(adjSet p S u).card by rw [hd u hu];decide)
  obtain ⟨hv,huv⟩ := mem_adjSet.mp hv
  obtain ⟨z,hz,hzu,hzv,hu',hv',h1,h2⟩ := at_nine_neighbours ho hn hs hw hg he hu hv huv
    (hd u hu) (hd v hv)
  let A : Finset (Fin n) := {u,v,z}
  have hA : A⊆S := Finset.insert_subset hu (Finset.insert_subset hv
    (Finset.singleton_subset_iff.mpr hz))
  have h3 : A.card=3 := by
    unfold A
    rw [Finset.card_insert_of_notMem (by simp [huv.ne,hzu.symm]),Finset.card_pair hzv.symm]
  have huA := Finset.sdiff_union_of_subset hA
  have h6 : (S \ A).card=2*3 := by rw [Finset.card_sdiff_of_subset hA,hS,h3]
  have hh : w<floorPay p t ((S \ A) ∪ A) k a := by rwa [huA]
  have hdis : Disjoint (S \ A) A := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have h5 : 5≤A.card := (even_comp_reduces ho hn p t hdis
    (triangle_closed hu hv hz hu' hv' huv.ne h1 h2 (hd z hz)) (by decide : 0<3)
    h6 (by rw [huA];exact hs) a hw hh).1
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
