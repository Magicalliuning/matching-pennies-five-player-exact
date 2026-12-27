import FiniteQ

/-! The game is equivalent to a cross condition on two families of edge subsets.
The winning families need only be specified by lists of configurations, because
the local tables can be recovered by taking their upward closures. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction

variable {n : ℕ}

def CrossCover (A B : Finset (Outcome n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ i : Fin n,
    ∃ d : SeenDie n i, x d.val = true ∧ y d.val = false

def qWeight (p : Die n → ℚ) (A : Finset (Outcome n)) : ℚ :=
  ∑ z ∈ A, qMass p z

def CoverBound (n : ℕ) : Prop :=
  ∀ (p : Die n → ℚ) (A B : Finset (Outcome n)), CrossCover A B →
    (∀ d, 0 ≤ p d ∧ p d ≤ 1) →
    ∀ x : ℚ, 0 ≤ x → x ≤ 1 →
       min (qWeight p A) (qWeight p B) ≤ qCap ((n-3)/2) x

def wins (t : QTable n) (b : Bool) : Finset (Outcome n) :=
  Finset.univ.filter (fun z => ∀ i, t i (fun d => z d.val) = b)

lemma mem_wins (t : QTable n) (b : Bool) (z : Outcome n) :
    z ∈ wins t b ↔ ∀ i, t i (fun d => z d.val) = b := by simp [wins]

theorem wins_cover {t : QTable n} (ht : ∀ i, Monotone (t i)) :
    CrossCover (wins t true) (wins t false) := by
  intro x hx y hy i
  have hx' := (mem_wins t true x).mp hx i
  have hy' := (mem_wins t false y).mp hy i
  by_contra hn
  have h : (fun d : SeenDie n i => x d.val) ≤ (fun d => y d.val) := by
    intro d
    change x d.val ≤ y d.val
    cases h1 : x d.val <;> cases h2 : y d.val <;> try decide
    exact False.elim (hn ⟨d,h1,h2⟩)
  have bad := ht i h
  rw [hx',hy'] at bad
  exact (by decide : ¬ true ≤ false) bad

def upTable (A : Finset (Outcome n)) : QTable n :=
  fun i z => decide (∃ x ∈ A, ∀ d : SeenDie n i, x d.val ≤ z d)

lemma upTable_iff (A : Finset (Outcome n)) (i : Fin n) (z : SeenDie n i → Bool) :
    upTable A i z = true ↔ ∃ x ∈ A, ∀ d : SeenDie n i, x d.val ≤ z d := by
  exact decide_eq_true_iff

lemma upTable_mono (A : Finset (Outcome n)) (i : Fin n) :
    Monotone (upTable A i) := by
  intro z v h
  cases e : upTable A i z with
  | false => exact Bool.false_le _
  | true =>
    obtain ⟨x,hx,hz⟩ := (upTable_iff _ _ _).mp e
    have he := (upTable_iff A i v).mpr ⟨x,hx,fun d => (hz d).trans (h d)⟩
    rw [he]

theorem cover_wins {A B : Finset (Outcome n)} (h : CrossCover A B) :
    A ⊆ wins (upTable A) true ∧ B ⊆ wins (upTable A) false := by
  constructor
  · intro x hx
    refine (mem_wins _ _ _).mpr fun i => ?_
    exact (upTable_iff _ _ _).mpr ⟨x,hx,fun _ => le_rfl⟩
  · intro y hy
    refine (mem_wins _ _ _).mpr fun i => ?_
    cases e : upTable A i (fun d => y d.val) with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hxy⟩ := (upTable_iff _ _ _).mp e
      obtain ⟨d,h1,h2⟩ := h x hx y hy i
      have he : x d.val ≤ y d.val := hxy d
      rw [h1,h2] at he
      exact False.elim ((by decide : ¬ true ≤ false) he)

lemma wins_heads (p : Die n → ℚ) (t : QTable n) :
    qWeight p (wins t true) = qHeads p t := by
  unfold qWeight wins qHeads
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∀ i, t i (fun d => z d.val) = true
  · simp [h,qVal]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [qVal,hi]),mul_zero]

lemma wins_tails (p : Die n → ℚ) (t : QTable n) :
    qWeight p (wins t false) = qTails p t := by
  unfold qWeight wins qTails
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∀ i, t i (fun d => z d.val) = false
  · simp [h,qVal]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    have he : t i (fun d => z d.val) = true := by simpa using hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [qVal,he]),mul_zero]

lemma weight_mono {p : Die n → ℚ} (hp : ∀ d, 0 ≤ p d ∧ p d ≤ 1)
    {A B : Finset (Outcome n)} (h : A ⊆ B) : qWeight p A ≤ qWeight p B := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro z _ _
  unfold qMass
  apply Finset.prod_nonneg
  intro d _
  split
  · exact (hp d).1
  · exact sub_nonneg.mpr (hp d).2

theorem coverBound_iff (hn : Odd n) (h5 : 5 ≤ n) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔ CoverBound n := by
  rw [ratBound_iff hn h5]
  constructor
  · intro h p A B hc hp x hx hx'
    obtain ⟨ha,hb⟩ := cover_wins hc
    have ht := h p (upTable A) (upTable_mono A) hp x hx hx'
    rw [← wins_heads,← wins_tails] at ht
    exact (min_le_min (weight_mono hp ha) (weight_mono hp hb)).trans ht
  · intro h p t ht hp x hx hx'
    have he := h p _ _ (wins_cover ht) hp x hx hx'
    rw [wins_heads,wins_tails] at he
    exact he

#print axioms wins_cover
#print axioms cover_wins
#print axioms coverBound_iff

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
