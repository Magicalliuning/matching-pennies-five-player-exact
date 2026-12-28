import WireBalance
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

variable {x : Load} {r : ℝ} {i : Player}

lemma add_capacity (x : Load) (i : Player) (hn : ∀ j, 0 ≤ x j)
    (hd : (∑ j ∈ nbrs i, x j) ≤ x i) :
    ∃ q : Bias, total q=Real.exp (-x i) ∧ ∀ j, rate q j ≤ Real.exp (-x j) := by
  have hc : 0 < (nbrs i).card := by
    unfold nbrs
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)];decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hc
  have hi := (Finset.mem_erase.mp hk).1.symm
  let u := ∑ j ∈ nbrs i, x j
  obtain ⟨q,hq,hr⟩ := (star_plan x i hn).add (single hi (sub_nonneg.mpr hd))
  refine ⟨q,?_,fun j => ?_⟩
  · rw [hq]
    congr 2
    ring
  · rw [hr,Real.exp_le_exp,neg_le_neg_iff]
    by_cases hj : j=i
    · subst j
      simp [onPair]
    · simp only [if_neg hj]
      apply le_add_of_nonneg_right
      unfold onPair
      split
      · exact sub_nonneg.mpr hd
      · exact le_rfl

theorem realize (hn : ∀ i, 0 ≤ x i) (h : ∑ i, x i ≤ 2*r) (hl : ∀ i, x i ≤ r) :
    ∃ q : Bias, Real.exp (-r) ≤ total q ∧ ∀ i, rate q i ≤ Real.exp (-x i) := by
  let s := (∑ i, x i)/2
  have hs : ∑ i, x i=2*s := by unfold s;ring
  by_cases hh : ∀ i, x i ≤ s
  · obtain ⟨q,hq,hq'⟩ := balanced hn hs hh
    exact ⟨q,by rw [hq,Real.exp_le_exp];linarith,fun i => (hq' i).le⟩
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have hd : (∑ j ∈ nbrs i, x j) ≤ x i := by
    unfold nbrs
    linarith only [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),hs,hi]
  obtain ⟨q,hq,hq'⟩ := add_capacity x i hn hd
  exact ⟨q,by rw [hq,Real.exp_le_exp];exact neg_le_neg (hl i),hq'⟩

lemma feasible_full (y : Player → ℝ) (hy : ∀ i, 0 < y i) (hu : ∀ i, y i ≤ 1)
    (hr : 0 < r) (h1 : ∀ i, r ≤ y i) (h2 : r^2 ≤ ∏ i, y i) :
    ∃ q : Bias, r ≤ total q ∧ ∀ i, rate q i ≤ y i := by
  let x := fun i => -Real.log (y i)
  have hn : ∀ i, 0 ≤ x i :=
    fun i => neg_nonneg.mpr (Real.log_nonpos (hy i).le (hu i))
  have ha : ∑ i, x i ≤ 2*(-Real.log r) := by
    have hh := Real.log_le_log (pow_pos hr 2) h2
    rw [Real.log_pow,Real.log_prod (fun i _ => (hy i).ne')] at hh
    unfold x
    rw [Finset.sum_neg_distrib]
    norm_num at hh
    linarith only [hh]
  obtain ⟨q,hq,hq'⟩ := realize hn ha (fun i => neg_le_neg (Real.log_le_log hr (h1 i)))
  refine ⟨q,by simpa only [neg_neg,Real.exp_log hr] using hq,?_⟩
  intro i
  simpa only [x,neg_neg,Real.exp_log (hy i)] using hq' i

lemma feasible {S : Team} (y : Player → ℝ) (hy : ∀ i ∈ S, 0 < y i)
    (hu : ∀ i ∈ S, y i ≤ 1) (hr : 0 < r) (hm : r ≤ 1)
    (h1 : ∀ i ∈ S, r ≤ y i) (h2 : r^2 ≤ ∏ i ∈ S, y i) :
    ∃ q : Bias, r ≤ total q ∧ ∀ i ∈ S, rate q i ≤ y i := by
  let z := fun i => if i ∈ S then y i else 1
  have hz (i) : 0 < z i := by unfold z;split;apply hy;assumption;exact zero_lt_one
  have hz' (i) : z i ≤ 1 := by unfold z;split;apply hu;assumption;exact le_rfl
  have ha (i) : r ≤ z i := by unfold z;split;apply h1;assumption;exact hm
  have he : ∏ i, z i = ∏ i ∈ S, y i := by
    unfold z
    rw [←Finset.prod_filter]
    simp
  obtain ⟨q,hq,hq'⟩ := feasible_full z hz hz' hr ha (by rwa [he])
  exact ⟨q,hq,fun i hi => by simpa only [z,if_pos hi] using hq' i⟩

variable {t : Tab} {p : Bias} {w : ℝ} {d : Axis} {b : Bool}

lemma probSet_required (ht : Least p t (value 7) w) (L : Batch)
    (hl : ∀ a ∈ L, Forces t p a b) : 0 < probSet p b L := by
  obtain ⟨z,hz⟩ := ht.winning b
  apply Finset.prod_pos
  intro a ha
  simpa only [hl a ha z hz] using support.mp hz.1 a

theorem budget (ht : Least p t (value 7) w) (hl : d ∈ live p) (hd : Forces t p d b)
    (K : Player → Batch) (hk : ∀ i ∈ d.valᶜ, K i ⊆ extAt d.valᶜ i)
    (hu : ∀ i ∈ d.valᶜ, ∀ a ∈ K i, Forces t p a b)
    (hr : 0 < r) (hm : r ≤ 1) (h1 : ∀ i ∈ d.valᶜ, r ≤ probSet p b (K i))
    (h2 : r^2 ≤ ∏ i ∈ d.valᶜ, probSet p b (K i)) :
    side w b * r ≤ prob (p d) b * (∏ i ∈ d.valᶜ, probSet p b (K i)) := by
  obtain ⟨q,hq,hq'⟩ := feasible (fun i => probSet p b (K i))
    (fun i hi => probSet_required ht (K i) (hu i hi)) (fun _ _ => probSet_le _ _ _)
    hr hm h1 h2
  exact (mul_le_mul_of_nonneg_left hq (side_pos ht.weight b).le).trans
    (selected_budget ht hl hd K hk hu hq')

theorem alternative (ht : Least p t (value 7) w) (hl : d ∈ live p) (hd : Forces t p d b)
    (K : Player → Batch) (hk : ∀ i ∈ d.valᶜ, K i ⊆ extAt d.valᶜ i)
    (hu : ∀ i ∈ d.valᶜ, ∀ a ∈ K i, Forces t p a b) :
    (side w b)^2 ≤ prob (p d) b ^ 2 * (∏ i ∈ d.valᶜ, probSet p b (K i)) ∨
      ∃ j ∈ d.valᶜ, side w b ≤ prob (p d) b *
        (∏ i ∈ (d.valᶜ).erase j, probSet p b (K i)) := by
  let S := d.valᶜ
  let y := fun i => probSet p b (K i)
  let P := ∏ i ∈ S, y i
  have hy (i) (hi : i ∈ S) : 0 < y i := probSet_required ht _ (hu i hi)
  have hv (i) (_ : i ∈ S) : y i ≤ 1 := probSet_le _ _ _
  have hp : 0 < P := Finset.prod_pos hy
  have hc : S.card=5 := by unfold S;rw [Finset.card_compl,d.property];rfl
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S y (Finset.card_pos.mp (by omega))
  rcases le_total (Real.sqrt P) (y j) with h|h
  · left
    have he := budget ht hl hd K hk hu (Real.sqrt_pos.mpr hp)
      (h.trans (hv j hj)) (fun i hi => h.trans (hmin i hi)) (Real.sq_sqrt hp.le).le
    have hx := pow_le_pow_left₀ (mul_nonneg (side_pos ht.weight b).le (Real.sqrt_nonneg _)) he 2
    change (side w b * Real.sqrt P)^2 ≤ (prob (p d) b*P)^2 at hx
    rw [mul_pow,Real.sq_sqrt hp.le,mul_pow] at hx
    apply le_of_mul_le_mul_right _ hp
    change side w b ^ 2 * P ≤ prob (p d) b ^ 2 * P * P
    linarith only [hx]
  · right
    refine ⟨j,hj,?_⟩
    have hh : (y j)^2 ≤ P := (pow_le_pow_left₀ (hy _ hj).le h 2).trans_eq (Real.sq_sqrt hp.le)
    have he := budget ht hl hd K hk hu (hy j hj) (hv j hj) hmin hh
    change side w b * y j ≤ prob (p d) b * ∏ i ∈ S, y i at he
    rw [←Finset.mul_prod_erase S y hj] at he
    apply le_of_mul_le_mul_right _ (hy j hj)
    linarith only [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
