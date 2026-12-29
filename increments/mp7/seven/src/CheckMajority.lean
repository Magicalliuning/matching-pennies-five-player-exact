import MajorityCount
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven.Residual
#print axioms Seven.Majority.cert
#print axioms Seven.Majority.certificate
#print axioms Seven.Majority.need
#print axioms Seven.Majority.majority
#print axioms Seven.Majority.Triple.cylinder_le
#print axioms Seven.Majority.maxima
#print axioms Seven.Majority.impossible
#print axioms Seven.Majority.off_mid
#print axioms Seven.Majority.size
#print axioms Seven.Residual.screened
#print axioms screen_iff
#print axioms seven_screen_iff
#check Seven.Majority.off_mid
#check Seven.Majority.size
#check seven_screen_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ ScreenCounter j := seven_screen_iff
