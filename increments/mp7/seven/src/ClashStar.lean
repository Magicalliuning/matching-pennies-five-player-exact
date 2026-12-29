import ClashNetwork

/-! Transfer lower bounds for individual pins to any nonnegative
response on the entire star. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Opposition
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w δ : ℝ}
  {i j : Player} {y : Roll} {g : Kernel}

lemma mass_pin (ht : Least p t (value 7) w) (hy : 0<mass p y)
    (hd : δ≤value 7) (e : Axis)
    (hh : e∈live p → δ≤winMass t (!b) (pin p e b)) :
    δ≤winMass t (!b) (pin p e (y e)) := by
  by_cases he : y e=b
  · by_cases hl : e∈live p
    · rw [he];exact hh hl
    have ho : ∀ z, 0<mass p z → z e=y e :=
      fun _ hz => Classical.byContradiction fun hn => hl (difference hz hy hn)
    have hu : winMass t (!b) p≤winMass t (!b) (pin p e (y e)) := by
      rw [winMass,winMass,←Extra.update_pin]
      apply avg_support_le
      intro z hz
      rw [←ho z hz,Function.update_eq_self]
    refine hd.trans (le_trans ?_ hu)
    cases b
    · exact ht.balancedH.ge
    exact ht.balancedT.ge
  have hu : winMass t (!b) p≤winMass t (!b) (pin p e (y e)) := by
    rw [winMass,winMass,←Extra.update_pin]
    apply avg_mono
    intro z
    change raw t (!b) Finset.univ z≤raw t (!b) Finset.univ _
    apply raw_falls ht.admissible
    intro a ha
    by_cases h : a=e
    · subst a; simp [he] at ha
    rwa [Function.update_of_ne h] at ha
  refine hd.trans (le_trans ?_ hu)
  cases b
  · exact ht.balancedH.ge
  exact ht.balancedT.ge

lemma marginal (t : Tab) (p : Bias) (y : Roll) (b : Bool) (hij : i≠j) :
    winMass t b (pin p (spoke i j) (y (spoke i j))) ≤
      avg p (fun z => person t b j (swapIn i z y)) := by
  have he (z : Roll) :
      person t b j (Function.update z (spoke i j) (y (spoke i j)))=person t b j (swapIn i z y) := by
    unfold person output
    congr 2
    funext d
    by_cases hi : i∈d.val.val
    · have hu := spoke_only hij hi d.property
      simp [swapIn,hu,spoke,hij]
    have hn : d.val≠spoke i j := fun hu => hi (by simp [hu,spoke,hij])
    simp [swapIn,hi,hn]
  rw [winMass,←Extra.update_pin]
  apply avg_mono
  intro z
  rw [←he]
  simpa [raw,person] using
    win_le_raw t b {j} (Function.update z (spoke i j) (y (spoke i j)))

lemma star_joint (ht : Admissible t) (p : Bias) (i : Player) (b : Bool) (y : Roll) (S : Team) :
    ∏ j∈S, avg p (fun z => person t (!b) j (swapIn i z y)) ≤
      avg p (fun z => raw t (!b) S (swapIn i z y)) := by
  have he {z z' : Roll} (hu : Towards b z z') :
      Towards b (swapIn i z y) (swapIn i z' y) := by
    intro d hd
    by_cases hi : i∈d.val
    · simpa [swapIn,hi] using hd
    simp only [swapIn,hi,↓reduceIte] at hd ⊢
    exact hu d hd
  induction S using Finset.induction_on with
  | empty => simp [raw,avg_one]
  | @insert j S hj ih =>
    let X := fun z => person t b j (swapIn i z y)
    let Y := fun z => raw t (!b) S (swapIn i z y)
    have hx : gentle b X := by
      constructor
      · intro z
        unfold X person output
        rcases ht.2 j (fun d => swapIn i z y d.val) with h|h <;>
          rw [h] <;> cases b <;> simp [face]
      intro z z' h
      exact (he h).on_row ht j
    have hy : Falls b Y := fun _ _ h => raw_falls ht S b _ _ (he h)
    have hh := negative hx hy p
    rw [Finset.prod_insert hj]
    refine le_trans (mul_le_mul_of_nonneg_left ih
      (avg_nonneg (fun _ => (face_range _ _).1) p)) ?_
    have hEq : (fun z => raw t (!b) (insert j S) (swapIn i z y)) =
        fun z => Y z-pair X Y z := by
      funext z
      unfold Y X pair
      rw [raw,Finset.prod_insert hj]
      change person t (!b) j _ * raw t (!b) S _ = _
      rw [person_flip];ring
    rw [hEq,avg_sub]
    simp only [person_flip,avg_compl]
    unfold X Y at hh ⊢
    linarith only [hh]

lemma all_inputs (ht : Least p t (value 7) w) (S : Team) (hi : i∉S)
    (hp : δ∈Set.Icc (0:ℝ) (value 7))
    (hpin : ∀ j∈S, spoke i j∈live p →
      δ≤winMass t (!b) (pin p (spoke i j) b))
    (hg : ∀ y, 0≤g y) (hu : Uses (star i) g) :
    δ^S.card*avg p g≤crossPay t p b S g := by
  rw [crossPay,Soft.pay,←avg_swap i p (fun z => g z*raw t (!b) S z),
    avg_comm p (fun z y => g (swapIn i z y)*raw t (!b) S (swapIn i z y)),
    ←avg_left]
  apply avg_support_le
  intro y hy
  have h (z : Roll) : g (swapIn i z y)=g y := hu _ _ (fun d hd =>
    by simp [swapIn,(Finset.mem_filter.mp hd).2])
  simp only [h,avg_left]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hg y)
  refine le_trans ?_ (star_joint ht.admissible p i b y S)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => hp.1)
  intro j hj
  have he : i≠j := fun hh => hi (hh.symm ▸ hj)
  exact (mass_pin ht hy hp.2 _ (hpin j hj)).trans (marginal t p y _ he)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
