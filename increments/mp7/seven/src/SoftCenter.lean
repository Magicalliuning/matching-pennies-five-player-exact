import FreeMatched

/-! A single distinguished player with a real-valued local factor.
Only the four selected players enter the outer Finner estimate. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p q : Bias} {t : Tab} {i : Player} {S : Team} {b : Bool} {g : Kernel}

def pay (t : Tab) (p : Bias) (b : Bool) (S : Team) (g : Kernel) :=
  avg p (fun z => g z*raw t b S z)
def weight (t : Tab) (q : Bias) (b : Bool) (S : Team) (i : Player) : Local 7 :=
  fun j z => if j ∈ S then outsideWeight t q i b j z else 1
def level (t : Tab) (p q : Bias) (b : Bool) (S : Team) (i : Player) :=
  (∑ j ∈ S, avg p (outsideWeight t q i b j))/4

lemma valid_weight (t : Tab) (q : Bias) (b : Bool) (S : Team) (i : Player) :
    Valid (weight t q b S i) := by
  have h := outside_valid t q i b
  constructor
  · intro j z
    unfold weight
    split
    · exact h.bound _ _
    · exact ⟨zero_le_one,le_rfl⟩
  · intro j x y he
    unfold weight
    rw [h.seen j _ _ he]

lemma weight_prod (t : Tab) (q : Bias) (b : Bool) (S : Team) (i : Player) (z : Roll) :
    (∏ j, weight t q b S i j z) = ∏ j ∈ S, outsideWeight t q i b j z := by
  unfold weight
  rw [←Finset.prod_filter]
  simp

lemma weight_avg (t : Tab) (p q : Bias) (b : Bool) (S : Team) (i : Player) :
    maxSq p (weight t q b S i) = ∏ j ∈ S, avg p (outsideWeight t q i b j) := by
  have he (j) : avg p (weight t q b S i j) =
      if j ∈ S then avg p (outsideWeight t q i b j) else 1 := by
    by_cases hj : j ∈ S
    · have hh : weight t q b S i j=outsideWeight t q i b j := by funext z;simp [weight,hj]
      rw [hh,if_pos hj]
    · have hh : weight t q b S i j=fun _ => 1 := by funext z;simp [weight,hj]
      rw [hh,avg_one,if_neg hj]
  unfold maxSq
  simp only [he]
  rw [←Finset.prod_filter]
  simp

lemma level_nn (t : Tab) (p q : Bias) (b : Bool) (S : Team) (i : Player) :
    0 ≤ level t p q b S i :=
  div_nonneg (Finset.sum_nonneg fun j _ => avg_nonneg
    (fun z => ((outside_valid t q i b).bound j z).1) _) (by norm_num)

lemma level_both (t : Tab) (p q : Bias) (b : Bool) (hi : i ∉ S) (hc : S.card=4) :
    level t p q (!b) S i = 1-level t p q b S i := by
  have he (j) (hj : j ∈ S) :
      avg p (outsideWeight t q i (!b) j)+avg p (outsideWeight t q i b j)=1 := by
    have h0 : i≠j := fun h => hi (h.symm ▸ hj)
    cases b
    · exact outside_complement t q p i j h0
    · rw [add_comm];exact outside_complement t q p i j h0
  unfold level
  rw [eq_sub_iff_add_eq,←add_div,←Finset.sum_add_distrib,Finset.sum_congr rfl he,
    Finset.sum_const,hc]
  norm_num

lemma alternatives (ht : Admissible t) (q : Bias) (b : Bool) (hi : i ∉ S) (z : Roll) :
    (∀ y, raw t b S (swapIn i z y)=0) ∨
    ∃ T ⊆ S, (∀ y, raw t b S (swapIn i z y)=beam i b T y) ∧
      (∏ j ∈ S, outsideWeight t q i b j z)=comparison q i b T := by
  classical
  let F := fun j y => face b (response t i j z y)
  have hne (j) (hj : j ∈ S) : i≠j := fun he => hi (he.symm ▸ hj)
  by_cases hbad : ∃ j ∈ S, ∀ y, F j y=0
  · obtain ⟨j,hj,he⟩ := hbad
    exact .inl fun y => Finset.prod_eq_zero hj (he y)
  push Not at hbad
  let R := fun j => F j=lamp (spoke i j) b
  refine .inr ⟨S.filter R,Finset.filter_subset _ _,?_,?_⟩
  · intro y
    unfold beam
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j hj => ?_
    change F j y=_
    by_cases hh : R j
    · rw [if_pos hh];exact congrFun hh y
    rw [if_neg hh]
    rcases response_cases ht (hne j hj) z b with h|h|h
    · obtain ⟨x,hx⟩ := hbad j hj
      exact (hx (h x)).elim
    · exact h y
    · exact (hh (funext h)).elim
  · unfold comparison
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j hj
    unfold outsideWeight
    rw [if_neg (hne j hj)]
    change avg q (F j)=_
    by_cases hh : R j
    · rw [if_pos hh,show F j=lamp (spoke i j) b from hh,lamp_mass]
    rw [if_neg hh]
    rcases response_cases ht (hne j hj) z b with h|h|h
    · obtain ⟨x,hx⟩ := hbad j hj
      exact (hx (h x)).elim
    · rw [show F j=fun _ => 1 from funext h,avg_one]
    · exact (hh (funext h)).elim

theorem bound (ht : Admissible t) (hi : i ∉ S) (hc : S.card=4)
    (hg : Uses (star i) g) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ T ⊆ S, avg p (fun z => g z * beam i b T z)^2 ≤ comparison q i b T * x^2) :
    pay t p b S g ≤ x * level t p q b S i ^ 2 := by
  let f := fun z => avg p (fun y => g (swapIn i z y)*raw t b S (swapIn i z y))
  have hweight := valid_weight t q b S i
  have he (z : Roll) : f z ^ 2 ≤ (∏ j, weight t q b S i j z)*x^2 := by
    rcases alternatives ht q b hi z with hh|⟨T,hT,hR,hQ⟩
    · have hz : f z=0 := by unfold f;simp only [hh,mul_zero,avg_const]
      rw [hz,zero_pow (by decide : 2≠0)]
      exact mul_nonneg (Finset.prod_nonneg fun j _ => (hweight.bound j z).1) (sq_nonneg _)
    · have hu (y : Roll) : g (swapIn i z y)=g y := by
        apply hg
        intro d hd
        simp [swapIn,(Finset.mem_filter.mp hd).2]
      rw [weight_prod,hQ]
      unfold f
      simp only [hu,hR]
      exact h T hT
  have hh := envelope hweight f (sq_nonneg _) he p
  have hh' : avg p f=pay t p b S g := avg_swap i p (fun z => g z * raw t b S z)
  rw [hh',weight_avg] at hh
  have hl : (∏ j ∈ S, avg p (outsideWeight t q i b j)) ≤ (level t p q b S i ^ 2)^2 :=
    prod_four hc (fun j => avg_nonneg (fun z => ((outside_valid _ _ _ _).bound j z).1) _)
  apply le_of_sq_le_sq _ (mul_nonneg hx (sq_nonneg _))
  rw [mul_pow,mul_comm (x^2)]
  exact hh.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
