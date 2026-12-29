import Standalone
open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R3
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.Aux.benchmark_max
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.Aux.group_pairs_lower
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.BinaryReduction.pure_witness
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.BinaryReduction.monotone_iff
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.SignedPair.identity
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.SignedPair.passes_iff
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.SignedPair.product_step
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.SignedPair.equalize
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.SignedPair.peel
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.H1
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.H2
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.main
#check OMA.R_matching_pennies_pairwise_shared_dice_R3.main
example : H1 → H2 → (∀ n : ℕ, Odd n → 5 ≤ n →
    IsGreatest (groupPairsValues ((n - 3) / 2)) (value n)) :=
  OMA.R_matching_pennies_pairwise_shared_dice_R3.main
