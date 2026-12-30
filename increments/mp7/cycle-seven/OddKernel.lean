import SevenEdge5

/-! Pruning at fixed benchmark. The ambient player count stays fixed,
so formerly shared inputs survive as private inputs at the opposite end. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open TriMatch LeafPeel SevenEdge5
noncomputable section
variable {n k : ℕ} {S : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a : I} {w : ℝ} {i j : Fin n}

def DenseOn (p : Die n → I) (U : Finset (Fin n)) :=
  ∀ i∈U, 2 ≤ (adjSet p U i).card

lemma prune_card (hi : i∈S) (hj : j∈S) (h : Adj p i j) :
    (S \ {i,j}).card+2=S.card ∧
      (liveIn p (S \ {i,j})).card+1 ≤ (liveIn p S).card := by
  have hs : ({i,j} : Finset (Fin n)) ⊆ S :=
    Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_pair h.ne] at hc
  obtain ⟨d,hd,hi',hj',hne⟩ := h
  have ht : d∈liveIn p S := Finset.mem_filter.mpr
    ⟨hd,by rwa [die_pair_eq hi' hj' hne]⟩
  have hu : d∉liveIn p (S \ {i,j}) := fun he =>
    (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he).2 hi')).2 (by simp)
  have he : insert d (liveIn p (S \ {i,j})) ⊆ liveIn p S := by
    apply Finset.insert_subset ht
    intro e he
    obtain ⟨he,hsub⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,hsub.trans Finset.sdiff_subset⟩
  have hh := Finset.card_le_card he
  rw [Finset.card_insert_of_notMem hu] at hh
  exact ⟨hc,hh⟩

lemma hall (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) : HallFree p S :=
  hall_free_of_ge ho (by omega) p t hs a
    ((hw.2 (seven_twenty_seven_mem _)).trans hg.le)

theorem prune {S : Finset (Fin n)} {k : ℕ} {a : I} (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    ∃ (U : Finset (Fin n)) (b : I) (r : ℕ), U⊆S ∧ 5≤U.card ∧
      U.card+2*r=S.card ∧ (liveIn p U).card+r≤(liveIn p S).card ∧
      DenseOn p U ∧ floorPay p t S k a ≤ floorPay p t U (k+r) b := by
  by_cases hd : DenseOn p S
  · exact ⟨S,a,0,Finset.Subset.refl _,witness_card_ge_five ho hn p t hs a hw hg,
      by omega,by omega,hd,le_rfl⟩
  unfold DenseOn at hd
  push Not at hd
  obtain ⟨i,hi,hlt⟩ := hd
  have hp := (hall ho hn hs hw hg).deg_pos hi
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (adjSet p S i).card=1 by omega)
  obtain ⟨hj',hij⟩ := mem_adjSet.mp (show j∈adjSet p S i by rw [hj];simp)
  obtain ⟨hc,he⟩ := prune_card hi hj' hij
  obtain ⟨b,hb⟩ := leaf_peel (k:=k) p t hi hj' hij.ne hj a
  obtain ⟨U,c,r,hU,h5,h1,h2,h3,h4⟩ := prune (S:=S \ {i,j}) (k:=k+1) (a:=b) ho hn (by omega) hw (hg.trans_le hb)
  exact ⟨U,c,r+1,hU.trans Finset.sdiff_subset,h5,by omega,by omega,h3,
    by rw [show k+(r+1)=k+1+r by omega];exact hb.trans h4⟩
termination_by S.card
decreasing_by omega

lemma count (hd : DenseOn p S) : S.card≤(liveIn p S).card := by
  have hh := Finset.sum_le_sum hd
  rw [sum_deg_eq_two_edges,Finset.sum_const,smul_eq_mul] at hh
  omega

theorem five_or_large (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hd : DenseOn p S) :
    (S.card=5 ∧ 8≤(liveIn p S).card) ∨ (7≤S.card ∧ S.card≤(liveIn p S).card) := by
  by_cases h : S.card=5
  · exact .inl ⟨h,(five_liveIn_ge_eight ho hn p t hs h a hw hg).2.2⟩
  have h5 := witness_card_ge_five ho hn p t hs a hw hg
  obtain ⟨m,hm⟩ := ho
  exact .inr ⟨by omega,count hd⟩
end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
