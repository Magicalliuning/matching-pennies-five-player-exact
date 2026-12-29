import Terminal
open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R3
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DicePrivate.sufficient
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceConnect.three
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceGlobal.bundle_binary
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceGlobal.relabel
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceConnect.competitive
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceStep.pair_mean
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DiceStep.residual
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R1.DicePenalty.ranked
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.share
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.remove
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.outside
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.base
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.H1
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.H2
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.descend
#print axioms OMA.R_matching_pennies_pairwise_shared_dice_R3.main
#check OMA.R_matching_pennies_pairwise_shared_dice_R3.main
example : H1 → H2 → (∀ n : ℕ, Odd n → 5 ≤ n →
    IsGreatest (groupPairsValues ((n - 3) / 2)) (value n)) :=
  OMA.R_matching_pennies_pairwise_shared_dice_R3.main
