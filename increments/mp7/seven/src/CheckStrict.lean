import StrictNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms BinaryReduction.Sparse.sort_only
#print axioms BinaryReduction.Sparse.approximate
#print axioms BinaryReduction.Sparse.dominate
#print axioms BinaryReduction.Sparse.binary
#print axioms StrictPair.payoff
#print axioms StrictPair.cover
#print axioms StrictPair.strict
#print axioms StrictPair.of_isolated
#print axioms StrictPair.good_iff
#print axioms StrictPair.signed_iff
#print axioms StrictPair.unique
#print axioms StrictPair.terminal
#print axioms Residual.strict_iff
#print axioms Residual.seven_strict_iff
#check BinaryReduction.Sparse.dominate
#check StrictPair.signed_iff
#check StrictPair.unique
#check Residual.seven_strict_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ StrictCounter j := seven_strict_iff
example {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    StrictCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := strict_iff hj he
