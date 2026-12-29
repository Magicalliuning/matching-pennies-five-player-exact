import OddLinks

/-! A directed packing alternative in every odd cardinality. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddLinks
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
  {i j k l a : α} {A B : Finset α}

lemma Longest.same (h : Longest R A) (hn : ¬Double R)
    (hi : i∉A) (hl : l∉A) (hil : i≠l)
    (hij : Edge R i j) (hla : Edge R l a) (hr : R i j) (hs : R l a)
    (hjk : Edge R j k) (hj : j∉B) (hk : k∉B) (hp : Paired R B)
    (he : A=insert j (insert k B)) : a=j := by
  by_contra haj
  by_cases hak : a=k
  · subst a
    exact h.no_swap hi hl hil hij hla hjk hj hk hp he
  have ha := h.hit hl hla
  rw [he] at ha hi hl
  have hb : a∈B := by simpa [haj,hak] using ha
  obtain ⟨b,T,hab,_,_,_,hB⟩ := hp.peel hb
  rw [hB] at hi hl hj hk
  simp only [Finset.mem_insert,not_or] at hi hl hj hk
  exact hn ⟨_,_,core hr hij.1 hjk (Ne.symm hi.2.1),
    core hs hla.1 hab (Ne.symm hl.2.2.2.1),
    by simp [hil.symm,hl.1,hl.2.1,haj,hak,Ne.symm hi.2.2.1,
      Ne.symm hi.2.2.2.1,Ne.symm hj.2.1,Ne.symm hk.2.1]⟩

variable [Fintype α]

lemma Longest.cover (h : Longest R A) (hi : i∉A) (hc : Aᶜ.card=1)
    (hr : i≠j) (he : R i j) : Cover R := by
  obtain ⟨k,T,hjk,hj,hk,hp,hA⟩ := h.1.peel (h.hit hi ⟨hr,.inl he⟩)
  have hu : insert i A=Finset.univ := by
    have hf : Aᶜ={i} := Eq.symm (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi))
      (by rw [hc,Finset.card_singleton]))
    rw [←Finset.singleton_union,←hf,Finset.union_comm,Finset.union_compl]
  rw [hA] at hi hu
  simp only [Finset.mem_insert,not_or] at hi
  refine ⟨_,T,core he hr hjk (Ne.symm hi.2.1),hp,by simp [hi.2.2,hj,hk],?_⟩
  simpa [Finset.insert_union,Finset.singleton_union] using hu

lemma Longest.obstruct (h : Longest R A) (hs : ¬ Star R) (hn : ¬Double R)
    (ht : ∀ i, ∃ j, i≠j ∧ R i j) (hc : 3≤Aᶜ.card) : False := by
  obtain ⟨i,hi,l,hl,hil⟩ := Finset.one_lt_card.mp (by omega : 1<Aᶜ.card)
  have hi' := Finset.mem_compl.mp hi
  have hl' := Finset.mem_compl.mp hl
  obtain ⟨j,hij,hr⟩ := ht i
  have e : Edge R i j := ⟨hij,.inl hr⟩
  obtain ⟨k,T,hjk,hj,hk,hp,hA⟩ := h.1.peel (h.hit hi' e)
  have hki : k≠i := fun hki => hi' (by rw [←hki,hA];simp)
  have hkl : k≠l := fun hkl => hl' (by rw [←hkl,hA];simp)
  have all (x : α) (hx : x∈Aᶜ) : x≠j ∧ R x j := by
    by_cases he : x=i
    · exact he.symm ▸ (show i≠j ∧ R i j from ⟨hij,hr⟩)
    obtain ⟨a,hxa,hv⟩ := ht x
    have hax := h.same hn hi' (Finset.mem_compl.mp hx) (Ne.symm he)
      e ⟨hxa,.inl hv⟩ hr hv hjk hj hk hp hA
    exact hax ▸ (show x≠a ∧ R x a from ⟨hxa,hv⟩)
  obtain ⟨a,hka,hu⟩ := ht k
  by_cases ha : a=j
  · subst a
    have h0 : k∉Aᶜ := fun hx => Finset.mem_compl.mp hx (by rw [hA];simp)
    apply hs
    refine ⟨j,insert k Aᶜ,by rw [Finset.card_insert_of_notMem h0];omega,?_⟩
    intro x hx
    exact (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸
      (show k≠j ∧ R k j from ⟨hka,hu⟩)) (all x)
  have hne : j≠l := (all l hl).1.symm
  by_cases hm : a∈A
  · have hat : a∈T := by
      rw [hA] at hm
      simpa [ha,hka.symm] using hm
    obtain ⟨b,U,hab,_,_,_,hT⟩ := hp.peel hat
    have ai : a≠i := fun he => hi' (he ▸ hm)
    have al : a≠l := fun he => hl' (he ▸ hm)
    have hb : b∈A := by rw [hA,hT];simp
    have bi : b≠i := fun he => hi' (he ▸ hb)
    have bl : b≠l := fun he => hl' (he ▸ hb)
    have bj : b≠j := fun he => hj (by rw [hT,←he];simp)
    have bk : b≠k := fun he => hk (by rw [hT,←he];simp)
    exact hn ⟨_,_,core hr hij ⟨hne,.inr (all l hl).2⟩ hil.symm,core hu hka hab bk,
      by simp [hki,hjk.1.symm,hkl,ai,ha,al,bi,bj,bl]⟩
  have hak : Edge R a k := ⟨hka.symm,.inr hu⟩
  by_cases he : i=a
  · have he' : l≠a := by rw [←he];exact hil.symm
    exact h.no_swap hl' hm he' ⟨hne.symm,.inl (all l hl).2⟩ hak hjk hj hk hp hA
  exact h.no_swap hi' hm he e hak hjk hj hk hp hA

theorem packing (hodd : Odd (Fintype.card α)) (ht : ∀ i, ∃ j, i≠j ∧ R i j) :
    Star R ∨ Double R ∨ Cover R := by
  by_cases hs : Star R
  · exact .inl hs
  by_cases hd : Double R
  · exact .inr (.inl hd)
  obtain ⟨A,hA⟩ := longest R
  obtain ⟨m,hm⟩ := hA.1.even
  obtain ⟨n,hn⟩ := hodd
  have bound := Finset.card_le_univ A
  have h : Aᶜ.card=1 ∨ 3≤Aᶜ.card := by rw [Finset.card_compl];omega
  rcases h with h|h
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<Aᶜ.card by omega)
    obtain ⟨j,hij,he⟩ := ht i
    exact .inr (.inr (hA.cover (Finset.mem_compl.mp hi) h hij he))
  exact (hA.obstruct hs hd ht h).elim

end OMA.S_matching_pennies_pairwise_shared_dice.OddLinks
