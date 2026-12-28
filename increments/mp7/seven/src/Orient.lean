import Star
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player} {F G S T : Team} {f : Player → Player}

def Duo (p : Bias) (t : Tab) (G : Team) :=
  ∃ i j, G={i,j} ∧ GoodEdge p t i j

def Bare (p : Bias) (t : Tab) (S : Team) :=
  ∀ i ∈ S, ∀ j, ¬GoodEdge p t i j

def Core (p : Bias) (t : Tab) (S : Team) :=
  ∃ r : Triangle, S=r.team ∧ Lead p t r.i r.j ∧
    (Lead p t r.j r.k ∨ Lead p t r.k r.j)

def ThreeDuo (p : Bias) (t : Tab) :=
  ∃ s : ThreeAway, s.last.Nonempty ∧ Duo p t s.first ∧ Duo p t s.second ∧ Duo p t s.third
def TwoDuo (p : Bias) (t : Tab) :=
  ∃ s : Split, Core p t s.first ∧ Duo p t s.second ∧ Duo p t s.third

lemma Duo.card (h : Duo p t F) : F.card=2 := by
  obtain ⟨i,j,rfl,he⟩ := h
  simp [he.1.1]

lemma Duo.incident (h : Duo p t F) (ht : Admissible t) (hi : i ∈ F) :
    ∃ j ∈ F, GoodEdge p t i j := by
  obtain ⟨u,v,hF,he⟩ := h
  rw [hF] at hi ⊢
  rcases (show i=u ∨ i=v by simpa using hi) with rfl|rfl
  · exact ⟨_,by simp,he⟩
  · exact ⟨_,by simp,he.flip ht⟩

lemma Duo.third (h : Duo p t F) (ht : Admissible t) (b : Bool) : PairOK t p b F := by
  obtain ⟨i,j,rfl,he⟩ := h
  exact he.third ht b

lemma Duo.avoid (h : Duo p t F) (ht : Admissible t) (he : GoodEdge p t i j)
    (hi : i ∉ F) : j ∉ F := by
  intro hj
  obtain ⟨k,hk,hk'⟩ := h.incident ht hj
  exact hi ((hk'.only ht (he.flip ht).1).symm ▸ hk)

lemma Rising.meet (h : Rising p t) (hs : Bare p t S) (hf : ∀ x, Lead p t x (f x))
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    i=f j ∨ f i=j ∨ f i=f j := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp
    (h.intersect (hf i) (hf j) (hs _ hi _) (hs _ hj _))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hx'
  rcases hx with rfl|rfl <;> tauto

lemma Rising.hits (h : Rising p t) (hs : Bare p t S) (hf : ∀ x, Lead p t x (f x))
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (he : f i=f j) :
    ∀ x ∈ S.erase (f i), f x = f i := by
  intro x hx
  obtain ⟨hxu,hx⟩ := Finset.mem_erase.mp hx
  by_cases xi : x=i
  · rw [xi]
  by_cases xj : x=j
  · rw [xj,he]
  have h1 := h.meet hs hf hi hx (Ne.symm xi)
  have h2 := h.meet hs hf hj hx (Ne.symm xj)
  rw [←he] at h2
  rcases h1 with h1|h1|h1
  · rcases h2 with h2|h2|h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact (hxu h2.symm).elim
    · exact h2.symm
  · exact (hxu h1.symm).elim
  · exact h1.symm

lemma Rising.bare_card (h : Rising p t) (ht : Admissible t) (hs : Bare p t S) :
    S.card ≤ 4 := by
  choose f hf using h.leads ht
  by_cases hex : ∃ i ∈ S, ∃ j ∈ S, i≠j ∧ f i=f j
  · obtain ⟨i,hi,j,hj,hne,he⟩ := hex
    have hc := h.at_most_three ht (S:=S.erase (f i)) (i:=f i) fun x hx =>
      (h.hits hs hf hi hj hne he x hx) ▸ hf x
    have hh := Finset.card_le_card (show S ⊆ insert (f i) (S.erase (f i)) by
      intro a ha
      by_cases heq : a=f i
      · rw [heq];simp
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq,ha⟩))
    exact le_trans hh ((Finset.card_insert_le _ _).trans (by omega))
  push Not at hex
  by_contra! h5
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hh : ∀ j ∈ S \ {i,f i}, f j=i := by
    intro j hj
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have ht' := h.meet hs hf hj hi hn.1
    exact (ht'.resolve_left hn.2).resolve_right (hex j hj i hi hn.1)
  have hpair : ({i,f i} : Team).card=2 := by simp [(hf i).1]
  have hl : S.card ≤ (S \ {i,f i}).card + ({i,f i}:Team).card :=
    Finset.card_le_card_sdiff_add_card
  have hu : 1 < (S \ {i,f i}).card := by omega
  obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp hu
  exact hex j (Finset.mem_sdiff.mp hj).1 k (Finset.mem_sdiff.mp hk).1 hne
    ((hh j hj).trans (hh k hk).symm)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
