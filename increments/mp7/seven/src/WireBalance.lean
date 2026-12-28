import WirePlan
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def positive (x : Load) : Team := Finset.univ.filter fun i => 0 < x i

variable {x : Load} {r s : ℝ} {i j : Player}

lemma pos_mem : i ∈ positive x ↔ 0 < x i := by simp [positive]

lemma sum_pair (hne : i ≠ j) (s : ℝ) : ∑ k, onPair i j s k = 2*s := by
  have he : onPair i j s = fun k => (if k=i then s else 0)+(if k=j then s else 0) := by
    funext k
    by_cases hh : k=i
    · subst k;simp [onPair,hne]
    · simp [onPair,hh]
  rw [he,Finset.sum_add_distrib]
  simp [two_mul]

lemma two_positive (hn : ∀ i, 0 ≤ x i) (hh : ∑ i, x i=2*r) (hl : ∀ i, x i < r) :
    ∃ i j, i≠j ∧ 0<x i ∧ 0<x j := by
  have hp : 0 < r := lt_of_le_of_lt (hn 0) (hl 0)
  obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have ht : ∑ i, x i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith only [hh,ht,hp]
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ nbrs i, 0 < x j := by
    by_contra! h
    have ht := Finset.sum_nonpos h
    have hu := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    unfold nbrs at ht
    linarith only [hu,ht,hh,hl i,hp]
  exact ⟨i,j,(Finset.mem_erase.mp hj).1.symm,hi,hj'⟩

lemma fewer (hs : 0 ≤ s) (he : s=x i ∨ s=x j) :
    (positive (fun k => x k-onPair i j s k)).card < (positive x).card ∨ s=0 := by
  rcases hs.eq_or_lt with h|h
  · exact .inr h.symm
  left
  apply Finset.card_lt_card
  constructor
  · intro k hk
    have hx := pos_mem.mp hk
    have hg : 0 ≤ onPair i j s k := by unfold onPair;split <;> linarith
    exact pos_mem.mpr (by linarith only [hx,hg])
  · intro hsub
    rcases he with hi|hj
    · have hh := pos_mem.mp (hsub (pos_mem.mpr (show 0<x i by linarith)))
      simp [onPair,←hi] at hh
    · have hh := pos_mem.mp (hsub (pos_mem.mpr (show 0<x j by linarith)))
      simp [onPair,←hj] at hh

lemma balanced_aux (n : ℕ) (x : Load) (r : ℝ) (hn : ∀ i, 0 ≤ x i)
    (hh : ∑ i, x i=2*r) (hl : ∀ i, x i ≤ r) (hc : (positive x).card ≤ n) :
    Plan x r := by
  induction n generalizing x r with
  | zero =>
    have hu : positive x=∅ := Finset.card_eq_zero.mp (by omega)
    have he (i) : x i=0 := le_antisymm (le_of_not_gt fun hp => by
      have hz := pos_mem.mpr hp
      rw [hu] at hz
      exact Finset.notMem_empty _ hz) (hn i)
    exact saturated hn hh (i:=0) (by simp [he] at hh;rw [he,hh])
  | succ n ih =>
    by_cases hex : ∃ i, x i=r
    · obtain ⟨i,hi⟩ := hex
      exact saturated hn hh hi
    push Not at hex
    have ht (i) : x i < r := lt_of_le_of_ne (hl i) (hex i)
    obtain ⟨i,j,hij,hi,hj⟩ := two_positive hn hh ht
    let S := (nbrs i).erase j
    have hs : S.card=5 := by
      unfold S
      rw [Finset.card_erase_of_mem (show j ∈ nbrs i by simp [nbrs,hij.symm])]
      unfold nbrs
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)];rfl
    obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image S x (Finset.card_pos.mp (by omega))
    let s := min (min (x i) (x j)) (r-x k)
    have hs0 : 0 < s := lt_min (lt_min hi hj) (sub_pos.mpr (ht k))
    have hsi : s ≤ x i := min_le_of_left_le (min_le_left _ _)
    have hsj : s ≤ x j := min_le_of_left_le (min_le_right _ _)
    have hsk : s ≤ r-x k := min_le_right _ _
    let y := fun a => x a-onPair i j s a
    have h1 (a) : 0 ≤ y a ∧ y a ≤ r-s := by
      by_cases ha : a=i ∨ a=j
      · simp only [y,onPair,if_pos ha]
        rcases ha with rfl|rfl
        · exact ⟨sub_nonneg.mpr hsi,sub_le_sub_right (hl _) _⟩
        · exact ⟨sub_nonneg.mpr hsj,sub_le_sub_right (hl _) _⟩
      have hne : a∈S := by simp [S,nbrs,not_or.mp ha]
      simp only [y,onPair,if_neg ha,sub_zero]
      exact ⟨hn a,by linarith only [hk' a hne,hsk]⟩
    have h2 : ∑ a, y a=2*(r-s) := by
      unfold y
      rw [Finset.sum_sub_distrib,hh,sum_pair hij]
      ring
    have hy : Plan y (r-s) := by
      rcases min_choice (min (x i) (x j)) (r-x k) with hm|hm
      · have he : s=x i ∨ s=x j := by unfold s;rw [hm];exact min_choice _ _
        have h3 : (positive y).card < (positive x).card :=
          (fewer hs0.le he).resolve_right hs0.ne'
        exact ih y _ (fun a => (h1 a).1) h2 (fun a => (h1 a).2) (by omega)
      · have hne : ¬(k=i ∨ k=j) := by
          obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
          exact not_or.mpr ⟨(Finset.mem_erase.mp h2).1,h1⟩
        apply saturated (i:=k) (fun a => (h1 a).1) h2
        simp only [y,onPair,if_neg hne,sub_zero,s,hm,sub_sub_cancel]
    have hg := hy.add (single hij hs0.le)
    have he : (fun a => y a + onPair i j s a) = x := by
      funext a
      exact sub_add_cancel _ _
    rwa [he,sub_add_cancel] at hg

theorem balanced (hn : ∀ i, 0 ≤ x i) (hh : ∑ i, x i=2*r) (hl : ∀ i, x i ≤ r) :
    Plan x r := balanced_aux _ _ _ hn hh hl le_rfl

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
