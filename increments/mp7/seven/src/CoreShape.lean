import Orient
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player} {F G S T : Team}

lemma three_of (r : Triangle) (hc : S.card=3) (hi : r.i ∈ S) (hj : r.j ∈ S) (hk : r.k ∈ S) :
    S=r.team := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hc,r.team_card])
  simp [Triangle.team,Finset.insert_subset_iff,hi,hj,hk]

theorem Rising.bare_three (h : Rising p t) (ht : Admissible t) (hs : Bare p t S)
    (hc : S.card=3) (ho : ∀ i ∉ S, ∃ j ∉ S, GoodEdge p t i j) : Core p t S := by
  choose f hf using h.leads ht
  by_cases hex : ∃ i ∈ S, ∃ j ∈ S, i≠j ∧ f i=f j
  · obtain ⟨i,hi,j,hj,hne,he⟩ := hex
    have hu := h.hits hs hf hi hj hne he
    have hm : f i ∈ S := by
      by_contra hn
      obtain ⟨k,hk,hg⟩ := ho _ hn
      have hh : ∀ l ∈ insert k S, Lead p t l (f i) := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl|hmem
        · exact (hg.flip ht).1
        · have ht' : l ≠ f i := fun heq => hn (heq ▸ hmem)
          exact (hu l (Finset.mem_erase.mpr ⟨ht',hmem⟩)) ▸ hf l
      have hc' := h.at_most_three ht hh
      rw [Finset.card_insert_of_notMem hk,hc] at hc'
      omega
    let r : Triangle := ⟨i,f i,j,(hf i).1,by rw [he];exact (hf j).1.symm,hne.symm⟩
    exact ⟨r,three_of r hc hi hm hj,hf i,.inr (by change Lead p t j (f i);rw [he];exact hf _)⟩
  push Not at hex
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp
    (show 1 < (S.erase i).card by rw [Finset.card_erase_of_mem hi,hc];decide)
  obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
  have hstep (x : Player) (hx : x ∈ S) (hn : x ≠ i) (he : x ≠ f i) : f x=i :=
    ((h.meet hs hf hx hi hn).resolve_left he).resolve_right (hex x hx i hi hn)
  by_cases hh : j=f i
  · let r : Triangle := ⟨k,i,j,hki,hji.symm,hne⟩
    have he := hstep k hk hki (by rw [←hh];exact hne.symm)
    exact ⟨r,three_of r hc hk hi hj,(show Lead p t k i from he ▸ hf k),.inl (show Lead p t i j from hh.symm ▸ hf i)⟩
  have he := hstep j hj hji hh
  have hf' : k=f i := by
    by_contra hn
    exact hex j hj k hk hne (he.trans (hstep k hk hki hn).symm)
  let r : Triangle := ⟨j,i,k,hji,hki.symm,hne.symm⟩
  exact ⟨r,three_of r hc hj hi hk,(show Lead p t j i from he ▸ hf j),.inl (show Lead p t i k from hf'.symm ▸ hf i)⟩

lemma Duo.two_extra (h : Duo p t F) (ht : Admissible t) (ha : 4 < Fᶜ.card)
    (hr : Rising p t) : ∃ G, Duo p t G ∧ Disjoint F G := by
  have hh : ¬Bare p t Fᶜ := fun hb => ha.not_ge (hr.bare_card ht hb)
  unfold Bare at hh
  push Not at hh
  obtain ⟨i,hi,j,hg⟩ := hh
  have h1 := Finset.mem_compl.mp hi
  have h2 := h.avoid ht hg h1
  exact ⟨{i,j},⟨i,j,rfl,hg⟩,by simp [Finset.disjoint_right,h1,h2]⟩

theorem Rising.shape (h : Rising p t) (ht : Admissible t) : TwoDuo p t ∨ ThreeDuo p t := by
  have hn : ¬ Bare p t Finset.univ := by
    intro hs
    have hu := h.bare_card ht hs
    exact (by decide : ¬(Finset.univ : Team).card ≤ 4) hu
  have hf : ∃ F, Duo p t F := by
    unfold Bare at hn
    push Not at hn
    obtain ⟨i,_,j,hh⟩ := hn
    exact ⟨{i,j},i,j,rfl,hh⟩
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG,hFG⟩ := hF.two_extra ht (by rw [Finset.card_compl,hF.card];decide) h
  let S := (F ∪ G)ᶜ
  have hc : S.card = 3 := by
    unfold S
    rw [Finset.card_compl,Finset.card_union_of_disjoint hFG,hF.card,hG.card];rfl
  have hd : Disjoint S (F ∪ G) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_compl.mp h1) h2
  have hSF := (Finset.disjoint_union_right.mp hd).1
  have hSG := (Finset.disjoint_union_right.mp hd).2
  have ho : ∀ i ∉ S, ∃ j ∉ S, GoodEdge p t i j := by
    intro i hi
    have h0 : i ∈ F ∪ G := by simpa only [S,Finset.mem_compl,not_not] using hi
    rcases Finset.mem_union.mp h0 with h1|h1
    · obtain ⟨j,hj,hj'⟩ := hF.incident ht h1
      exact ⟨j,Finset.disjoint_right.mp hSF hj,hj'⟩
    · obtain ⟨j,hj,hj'⟩ := hG.incident ht h1
      exact ⟨j,Finset.disjoint_right.mp hSG hj,hj'⟩
  by_cases hs : Bare p t S
  · exact .inl ⟨⟨S,F,G,hSF,hSG,hFG,by rw [Finset.union_assoc,Finset.union_comm];exact Finset.union_compl _⟩,
      h.bare_three ht hs hc ho,hF,hG⟩
  unfold Bare at hs
  push Not at hs
  obtain ⟨i,hi,j,hij⟩ := hs
  have hj : j ∈ S := by
    have hh := Finset.mem_compl.mp hi
    exact Finset.mem_compl.mpr fun hj' => (Finset.mem_union.mp hj').elim
      (hF.avoid ht hij (fun h0 => hh (Finset.mem_union_left _ h0)))
      (hG.avoid ht hij (fun h0 => hh (Finset.mem_union_right _ h0)))
  let L : Team := {i,j}
  have hl : Duo p t L := ⟨i,j,rfl,hij⟩
  have hL : L ⊆ S := by simpa [L,Finset.insert_subset_iff] using And.intro hi hj
  have hLF := hSF.mono_left hL
  have hLG := hSG.mono_left hL
  let R := (F ∪ G ∪ L)ᶜ
  have hh : Disjoint (F ∪ G ∪ L) R :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp h2) h1
  obtain ⟨hFR,hGR⟩ := Finset.disjoint_union_left.mp (Finset.disjoint_union_left.mp hh).1
  have hR : R.card = 1 := by
    unfold R
    rw [Finset.card_compl,Finset.card_union_of_disjoint (hd.mono_left hL).symm,
      Finset.card_union_of_disjoint hFG,hF.card,hG.card,hl.card];rfl
  exact .inr ⟨⟨F,G,L,R,hFG,hLF.symm,hFR,hLG.symm,hGR,(Finset.disjoint_union_left.mp hh).2,
    Finset.union_compl _⟩,Finset.card_pos.mp (by show 0 < R.card;omega),hF,hG,hl⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
