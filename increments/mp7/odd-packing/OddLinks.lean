import Construction

/-! Matchings made from directed edges. Each pair needs only one
direction. These definitions work for arbitrary finite vertex sets. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddLinks
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
  {i j k l : α} {A B : Finset α}

def Edge (R : α → α → Prop) (i j : α) := i≠j ∧ (R i j ∨ R j i)

omit [DecidableEq α] in
lemma Edge.symm (h : Edge R i j) : Edge R j i :=
  ⟨h.1.symm,h.2.symm⟩

inductive Paired (R : α → α → Prop) : Finset α → Prop
  | empty : Paired R ∅
  | step {i j S} : Edge R i j → i∉S → j∉S → Paired R S →
      Paired R (insert i (insert j S))

lemma Paired.even (h : Paired R A) : Even A.card := by
  induction h with
  | empty => exact ⟨0,rfl⟩
  | @step i j S hij hi hj _ ih =>
    obtain ⟨n,hn⟩ := ih
    rw [Finset.card_insert_of_notMem (by simp [hij.1,hi]),Finset.card_insert_of_notMem hj]
    exact ⟨n+1,by omega⟩

lemma Paired.peel (h : Paired R A) (hi : i∈A) :
    ∃ j T, Edge R i j ∧ i∉T ∧ j∉T ∧ Paired R T ∧ A=insert i (insert j T) := by
  induction h with
  | empty => simp at hi
  | @step a b S hab ha hb hs ih =>
    by_cases h1 : i=a
    · subst i
      exact ⟨b,S,hab,ha,hb,hs,rfl⟩
    by_cases h2 : i=b
    · subst i
      exact ⟨a,S,hab.symm,hb,ha,hs,Finset.insert_comm _ _ _⟩
    have h3 : i∈S := by simpa [h1,h2] using hi
    obtain ⟨j,T,hij,hiT,hjT,hT,rfl⟩ := ih h3
    simp only [Finset.mem_insert,not_or] at ha hb
    refine ⟨j,insert a (insert b T),hij,by simp [h1,h2,hiT],
      by simp [Ne.symm ha.2.1,Ne.symm hb.2.1,hjT],
      .step hab ha.2.2 hb.2.2 hT,?_⟩
    ext x
    simp only [Finset.mem_insert]
    tauto

def Core (R : α → α → Prop) (S : Finset α) :=
  ∃ i j k, S={i,j,k} ∧ i≠j ∧ j≠k ∧ k≠i ∧ R i j ∧ (R j k ∨ R k j)

lemma Core.card (h : Core R A) : A.card=3 := by
  obtain ⟨i,j,k,rfl,hij,hjk,hki,_⟩ := h
  simp [hij,hjk,hki.symm]

lemma core (h : R i j) (hne : i≠j) (hk : Edge R j k) (hki : k≠i) :
    Core R {i,j,k} := ⟨i,j,k,rfl,hne,hk.1,hki,h,hk.2⟩

def Star (R : α → α → Prop) :=
  ∃ j, ∃ S : Finset α, 4≤S.card ∧ ∀ i∈S, i≠j ∧ R i j

def Double (R : α → α → Prop) :=
  ∃ A B, Core R A ∧ Core R B ∧ Disjoint A B

section
variable [Fintype α]

def Cover (R : α → α → Prop) :=
  ∃ A B, Core R A ∧ Paired R B ∧ Disjoint A B ∧ A∪B=Finset.univ

end

def Longest (R : α → α → Prop) (A : Finset α) :=
  Paired R A ∧ ∀ B, Paired R B → B.card≤A.card

lemma longest [Fintype α] (R : α → α → Prop) : ∃ A, Longest R A := by
  classical
  let X := Finset.univ.filter (Paired R)
  have he : X.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.empty⟩⟩
  obtain ⟨A,ha,hm⟩ := Finset.exists_max_image X Finset.card he
  exact ⟨A,(Finset.mem_filter.mp ha).2,fun B hb =>
    hm B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩

lemma Longest.hit (h : Longest R A) (hi : i∉A) (he : Edge R i j) : j∈A := by
  by_contra hj
  have hm := h.2 _ (.step he hi hj h.1)
  rw [Finset.card_insert_of_notMem (by simp [he.1,hi]),
    Finset.card_insert_of_notMem hj] at hm
  omega

lemma Longest.no_swap (h : Longest R A) (hi : i∉A) (hl : l∉A)
    (hil : i≠l) (hij : Edge R i j) (hlk : Edge R l k)
    (hjk : Edge R j k) (hj : j∉B) (hk : k∉B) (hp : Paired R B)
    (he : A=insert j (insert k B)) : False := by
  subst A
  simp only [Finset.mem_insert,not_or] at hi hl
  have h₁ : i∉insert l (insert k B) := by simp [hil,hi.2.1,hi.2.2]
  have h₂ : j∉insert l (insert k B) := by simp [Ne.symm hl.1,hjk.1,hj]
  have h₃ : l∉insert k B := by simp [hl.2.1,hl.2.2]
  have h₄ : i∉insert j (insert l (insert k B)) := by simp [hi.1,h₁]
  have hm := h.2 _ (.step hij h₁ h₂ (.step hlk hl.2.2 hk hp))
  rw [Finset.card_insert_of_notMem h₄,Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃,Finset.card_insert_of_notMem (show j∉insert k B by simp [hjk.1,hj]),
    Finset.card_insert_of_notMem hk] at hm
  omega

end OMA.S_matching_pennies_pairwise_shared_dice.OddLinks
