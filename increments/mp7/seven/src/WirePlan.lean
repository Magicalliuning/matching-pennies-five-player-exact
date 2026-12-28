import Wire

/-! Pairwise independent Bernoulli switches realizing given logarithmic
loads. A finite-dimensional argument, with no discretization. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
abbrev Load := Player → ℝ
def Plan (x : Load) (r : ℝ) :=
  ∃ q : Bias, total q=Real.exp (-r) ∧ ∀ i, rate q i=Real.exp (-x i)

def onPair (i j : Player) (s : ℝ) : Load := fun k => if k=i ∨ k=j then s else 0
def combine (p q : Bias) : Bias := fun a =>
  ⟨(p a:ℝ)*(q a:ℝ),mul_nonneg (p a).property.1 (q a).property.1,
    mul_le_one₀ (p a).property.2 (q a).property.1 (q a).property.2⟩

variable {x y : Load} {r s : ℝ} {i j : Player}

lemma empty : Plan (fun _ => 0) 0 := by
  refine ⟨fun _ => 1,?_,?_⟩
  · simp [total]
  · intro i
    simp [rate]

lemma Plan.add (hx : Plan x r) (hy : Plan y s) :
    Plan (fun i => x i+y i) (r+s) := by
  obtain ⟨p,hp,hp'⟩ := hx
  obtain ⟨q,hq,hq'⟩ := hy
  refine ⟨combine p q,?_,?_⟩
  · rw [neg_add,Real.exp_add,←hp,←hq]
    unfold total combine
    dsimp only
    rw [Finset.prod_mul_distrib]
  · intro i
    rw [neg_add,Real.exp_add,←hp',←hq']
    unfold rate combine
    dsimp only
    rw [Finset.prod_mul_distrib]

lemma single (hne : i ≠ j) (hs : 0 ≤ s) : Plan (onPair i j s) s := by
  let a := spoke i j
  let q : Bias := fun d => if d=a then
    ⟨Real.exp (-s),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩ else 1
  have he (D : Batch) : (∏ d ∈ D, (q d:ℝ)) = if a ∈ D then Real.exp (-s) else 1 := by
    by_cases ha : a ∈ D
    · rw [if_pos ha,Finset.prod_eq_single_of_mem a ha]
      · simp [q]
      · exact fun d _ hd => by simp [q,hd]
    · rw [if_neg ha]
      exact Finset.prod_eq_one fun d hd => by
        have hn : d ≠ a := fun h => ha (h ▸ hd)
        simp [q,hn]
  refine ⟨q,?_,?_⟩
  · rw [total,he,if_pos (Finset.mem_univ _)]
  intro k
  rw [rate,he]
  have hiff : a ∈ star k ↔ k=i ∨ k=j := by simp [star,a,spoke,hne]
  simp only [hiff,onPair]
  split <;> simp

def starLoad (x : Load) (i : Player) (S : Team) : Load :=
  fun k => if k=i then ∑ j ∈ S, x j else if k∈S then x k else 0

lemma makeStar (x : Load) (i : Player) (S : Team) (hi : i ∉ S)
    (hx : ∀ j ∈ S, 0 ≤ x j) : Plan (starLoad x i S) (∑ j ∈ S, x j) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : starLoad x i ∅=fun _ => 0 := by funext k;simp [starLoad]
    rw [he,Finset.sum_empty]
    exact empty
  | @insert j S hj ih =>
    have hij : i ≠ j := by intro he;exact hi (he.symm ▸ Finset.mem_insert_self j S)
    have hg := ih (fun h => hi (Finset.mem_insert_of_mem h))
      (fun k hk => hx k (Finset.mem_insert_of_mem hk))
    have he : starLoad x i (insert j S) =
        fun k => onPair i j (x j) k + starLoad x i S k := by
      funext k
      by_cases hki : k=i
      · subst k;simp [starLoad,onPair,Finset.sum_insert hj]
      by_cases hkj : k=j
      · subst k;simp [starLoad,onPair,hki,hj]
      · simp [starLoad,onPair,hki,hkj]
    rw [he,Finset.sum_insert hj]
    exact (single hij (hx _ (Finset.mem_insert_self j S))).add hg

lemma star_plan (x : Load) (i : Player) (hx : ∀ j, 0 ≤ x j) :
    Plan (fun k => if k=i then ∑ j ∈ nbrs i, x j else x k) (∑ j ∈ nbrs i, x j) := by
  have he : starLoad x i (nbrs i) = fun k => if k=i then ∑ j ∈ nbrs i, x j else x k := by
    funext k
    by_cases hh : k=i <;> simp [starLoad,hh,nbrs]
  rw [←he]
  exact makeStar _ _ _ (by simp [nbrs]) (fun j _ => hx j)

lemma saturated (hn : ∀ j, 0 ≤ x j) (h : ∑ j, x j=2*r) (he : x i=r) :
    Plan x r := by
  have hh : ∑ j ∈ nbrs i, x j=r := by
    have hu := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    unfold nbrs
    linarith only [hu,h,he]
  have heq : (fun k => if k=i then ∑ j ∈ nbrs i, x j else x k)=x := by
    funext k
    split
    · next hki => rw [hki,hh,he]
    · rfl
  have hp := star_plan x i hn
  rwa [heq,hh] at hp

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
