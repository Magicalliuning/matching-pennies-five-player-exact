import PackLead

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Packing
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player} {A B C U : Team}

lemma finish (h : Large p t) (ht : Admissible t) (ha : Core p t A)
    (hb : Link p t B) (hc : Link p t C) (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) : False := by
  have hs : A.card=3 := by obtain ⟨r,rfl,_⟩ := ha; exact r.team_card
  have hu : A∪B∪C=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
      Finset.card_union_of_disjoint hab,hs,hb.card,hc.card]
    rfl
  exact h.not_ge (Quartic.structured (s:=⟨A,B,C,hab,hac,hbc,hu⟩)
    ht ha (hb.carries ht) (hc.carries ht))

lemma no_three (h : Large p t) (ht : Admissible t) (hf : ∀ i, ∃ j, Lead p t i j)
    (ha : Link p t A) (hb : Link p t B) (hc : Link p t C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) : False := by
  have hu : (A∪B∪C)ᶜ.card=1 := by
    rw [Finset.card_compl,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
      Finset.card_union_of_disjoint hab,ha.card,hb.card,hc.card]; rfl
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hu
  obtain ⟨j,hj⟩ := hf i
  have hn : i∉A ∧ i∉B ∧ i∉C := by
    have hh : i∈(A∪B∪C)ᶜ := by rw [hi];simp
    simpa only [Finset.mem_compl,Finset.mem_union,not_or,and_assoc] using hh
  have hm : j∈A∪B∪C := by
    by_contra hx
    have hf' := Finset.mem_compl.mpr hx
    rw [hi,Finset.mem_singleton] at hf'
    exact hj.1 hf'.symm
  simp only [Finset.mem_union] at hm
  rcases hm with (hm|hm)|hm
  · exact finish h ht (ha.extend hn.1 hm hj) hb hc (by simp [hn.2.1,hab])
      (by simp [hn.2.2,hac]) hbc
  · exact finish h ht (hb.extend hn.2.1 hm hj) ha hc (by simp [hn.1,hab.symm])
      (by simp [hn.2.2,hbc]) hac
  · exact finish h ht (hc.extend hn.2.2 hm hj) ha hb (by simp [hn.1,hac.symm])
      (by simp [hn.2.1,hbc.symm]) hab

lemma forced (h : Large p t) (ht : Admissible t) (hf : ∀ i, ∃ j, Lead p t i j)
    (ha : Link p t A) (hb : Link p t B) (hd : Disjoint A B)
    (hi : i∉A) (hi' : i∉B) (hj : j∈A) (hh : Lead p t i j)
    (hk : k∉A) (hk' : k∉B) (hki : k ≠ i) (hl : Lead p t k l) : l=j := by
  have hj' := Finset.disjoint_left.mp hd hj
  by_contra hn
  by_cases hx : l∈B
  · exact meet ht h (ha.extend hi hj hh) (hb.extend hk' hx hl)
      (by simp [hki,hi',hk,hd])
  by_cases hy : l∈A
  · have hkj : k ≠ j := by rintro rfl; contradiction
    have hil : i ≠ l := by rintro rfl; contradiction
    exact no_three h ht hf ⟨i,j,rfl,hh⟩ ⟨k,l,rfl,hl⟩ hb
      (by simp [hki,hil.symm,hkj,hn]) (by simp [hi',hj']) (by simp [hk',hx])
  exact no_three h ht hf ⟨k,l,rfl,hl⟩ ha hb (by simp [hk,hy]) (by simp [hk',hx]) hd

lemma overload (h : Large p t) (ht : Admissible t) (hf : ∀ i, ∃ j, Lead p t i j)
    (ha : Link p t A) (hb : Link p t B) (hd : Disjoint A B)
    (hi : i∉A) (hi' : i∉B) (hj : j∈A) (hh : Lead p t i j) : False := by
  let U := (A∪B)ᶜ
  have hc : U.card=3 := by
    unfold U
    rw [Finset.card_compl,Finset.card_union_of_disjoint hd,ha.card,hb.card];rfl
  have hu (x : Player) (hx : x∈U) : x∉A ∧ x∉B := by simpa [U] using hx
  have htgt (x : Player) (hx : x∈U) : Lead p t x j := by
    by_cases he : x=i
    · exact he.symm ▸ hh
    obtain ⟨y,hy⟩ := hf x
    exact (forced h ht hf ha hb hd hi hi' hj hh (hu x hx).1 (hu x hx).2 he hy) ▸ hy
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0<(A.erase j).card by
    rw [Finset.card_erase_of_mem hj,ha.card];decide)
  obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
  have hk' := Finset.disjoint_left.mp hd hk
  obtain ⟨l,hl⟩ := hf k
  by_cases he : l=j
  · have hs : k∉U := fun hx => (hu _ hx).1 hk
    have hh' := incoming (A:=insert k U) (i:=j) h ht (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact he ▸ hl
      · exact htgt x hx)
    rw [Finset.card_insert_of_notMem hs,hc] at hh'
    omega
  have hla : l∉A := by
    have heq : A={k,j} := by
      symm
      apply Finset.eq_of_subset_of_card_le _ (by rw [ha.card]; simp [hne])
      simp [Finset.insert_subset_iff,hk,hj]
    rw [heq]
    simp [hl.1.symm,he]
  have hj' := Finset.disjoint_left.mp hd hj
  have hki : k ≠ i := by rintro rfl; contradiction
  by_cases hlb : l∈B
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(U.erase i).card by
      rw [Finset.card_erase_of_mem (show i∈U by simp [U,hi,hi']),hc];decide)
    obtain ⟨hxi,hx⟩ := Finset.mem_erase.mp hx
    have hxk : x ≠ k := by rintro rfl;exact (hu _ hx).1 hk
    have hxj : x ≠ j := by rintro rfl;exact (hu _ hx).1 hj
    exact meet ht h ((show Link p t {i,j} from ⟨i,j,rfl,hh⟩).extend
      (by simp [hxi,hxj]) (by simp) (htgt x hx)) (hb.extend hk' hlb hl)
      (by simp [hxk.symm,(hu _ hx).2,hki,hi',hne,hj'])
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(U.erase l).card by
    rw [Finset.card_erase_of_mem (show l∈U by simp [U,hla,hlb]),hc];decide)
  obtain ⟨hxl,hx⟩ := Finset.mem_erase.mp hx
  have hxk : x ≠ k := by rintro rfl;exact (hu _ hx).1 hk
  exact no_three h ht hf ⟨x,j,rfl,htgt x hx⟩ ⟨k,l,rfl,hl⟩ hb
    (by simp [hxk.symm,hxl.symm,hne,he]) (by simp [(hu _ hx).2,hj']) (by simp [hk',hlb])

theorem directed (ht : Admissible t) (hf : ∀ i, ∃ j, Lead p t i j) :
    productScore p t ^ 2 ≤ (161/200)*(301/500) := by
  by_contra! h
  obtain ⟨A,B,ha,hb,hd⟩ := two_links h ht hf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(A∪B)ᶜ.card by
    rw [Finset.card_compl,Finset.card_union_of_disjoint hd,ha.card,hb.card];decide)
  obtain ⟨hi,hi'⟩ : i∉A ∧ i∉B := by simpa using hi
  obtain ⟨j,hj⟩ := hf i
  by_cases hja : j∈A
  · exact overload h ht hf ha hb hd hi hi' hja hj
  by_cases hjb : j∈B
  · exact overload h ht hf hb ha hd.symm hi' hi hjb hj
  exact no_three h ht hf ⟨i,j,rfl,hj⟩ ha hb (by simp [hi,hja]) (by simp [hi',hjb]) hd

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Packing
