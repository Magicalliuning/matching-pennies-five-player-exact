import ResidualWitness
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven.Residual
#print axioms leaf_pair
#print axioms no_tips
#print axioms graph
#print axioms decode
#print axioms prices_of
#print axioms of_least
#print axioms realize
#print axioms lift
#print axioms extract
#print axioms counter_iff
#print axioms residual_iff
#print axioms seven_iff_no_witness
#check realize
#check counter_iff
#check seven_iff_no_witness
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ Counter j := seven_iff_no_witness
