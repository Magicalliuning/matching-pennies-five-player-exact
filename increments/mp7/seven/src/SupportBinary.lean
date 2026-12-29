import SupportSort

namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Sparse
open MeasureTheory Rigidity
noncomputable section
variable {n : ℕ} {S : Finset (Die n)} {F : Local n}

lemma binary (p : Die n → I) (hf : Valid F) (hc : Covers S)
    (h : ∀ i z y, (∀ d∈S, z d=y d) → (∀ d∉live p, z d=y d) → F i z=F i y) :
    ∃ (q : Die n → I) (t : Table n), Admissible t ∧ live q⊆S ∧
      allProb p F ≤ headPoly q t ∧
      allProb p (fun i z => 1-F i z) ≤ tailPoly q t := by
  obtain ⟨x,hx,_⟩ := avg_pos (p:=p) (g:=fun _ => 1) (by rw [avg_one];exact zero_lt_one)
  let fixed (z : Outcome n) : Outcome n := fun d => if d∈live p then z d else x d
  let response (i : Fin n) (z : Outcome n) : I := ⟨F i (fixed z),hf.bound i _⟩
  let g (i : Fin n) (u : Ω n) := response i (bits p u)
  have hm (i : Fin n) : Measurable (g i) := by
    have hw : Measurable (response i) := measurable_of_finite _
    exact hw.comp (measurable_pi_lambda _ fun d =>
      Measurable.ite ((measurableSet_Iic (a:=p d)).preimage (measurable_pi_apply d))
        measurable_const measurable_const)
  have hv : Visible g := by
    intro i u v he
    apply Subtype.ext
    apply hf.seen
    intro d hd
    simp [fixed,bits,he d hd]
  have ho : On S g := by
    intro i u v he
    apply Subtype.ext
    apply h
    · intro d hd; simp [fixed,bits,he d hd]
    intro d hd; simp [fixed,hd]
  obtain ⟨q,t,ht,hq,hH,hT⟩ := dominate hm hv ho hc
  have eq (b : Bool) : eventValue b g =
      avg p (fun z => ∏ i, face b (⟨F i z,hf.bound i z⟩ : I)) := by
    unfold eventValue g
    rw [finite_integral p (fun z => ∏ i, face b (response i z))]
    apply Finset.sum_congr rfl
    intro z _
    rcases (mass_good p z).eq_or_lt with hz|hz
    · rw [←hz,zero_mul,zero_mul]
    have hu : fixed z=z := by
      funext d
      by_cases hd : d∈live p
      · simp [fixed,hd]
      have he : x d=z d := Classical.byContradiction fun hn => hd (difference hx hz hn)
      simp [fixed,hd,he]
    simp only [response,hu]
  rw [eq true] at hH
  rw [eq false] at hT
  exact ⟨q,t,ht,hq,hH,hT⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Sparse
