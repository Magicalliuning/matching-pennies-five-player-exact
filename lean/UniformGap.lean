import Pareto

namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Pareto
open MeasureTheory
variable {n : ℕ}

lemma heads_nonneg (f : Profile n) : 0 ≤ probAllHeads f := by
  unfold probAllHeads
  apply integral_nonneg
  intro u
  apply Finset.prod_nonneg
  intro i _
  exact (f i (fun d => u d.val)).property.1

lemma tails_nonneg (f : Profile n) : 0 ≤ probAllTails f := by
  unfold probAllTails
  apply integral_nonneg
  intro u
  apply Finset.prod_nonneg
  intro i _
  exact sub_nonneg.mpr (f i (fun d => u d.val)).property.2

theorem uniform_product_gap (hn : 2 ≤ n) (ho : Odd n) :
    ∃ C : ℝ, C < ((1:ℝ)/2)^n ∧
      ∀ f : Profile n, (∀ i, Measurable (f i)) → probAllHeads f * probAllTails f ≤ C := by
  let obj := fun z : Param n => headPoly z.1 z.2 * tailPoly z.1 z.2
  have hcont : Continuous obj := (both_cont (n:=n)).1.mul (both_cont (n:=n)).2
  obtain ⟨x,hx,ht⟩ := (admissible_closed n).isCompact.exists_isMaxOn
    (adm_nonempty n) hcont.continuousOn
  change Admissible x.2 at hx
  refine ⟨obj x,Rigidity.strict_admissible hx x.1 ho,?_⟩
  intro f hf
  obtain ⟨p,t,ha,hH,hT⟩ := dominate hn f hf
  have hp : 0 ≤ headPoly p t := (heads_nonneg f).trans hH
  have h1 : probAllHeads f * probAllTails f ≤ obj (p,t) :=
    mul_le_mul hH hT (tails_nonneg f) hp
  have h2 : obj (p,t) ≤ obj x :=
    ht (show (p,t) ∈ {z : Param n | Admissible z.2} from ha)
  exact h1.trans h2

#print axioms uniform_product_gap
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Pareto
