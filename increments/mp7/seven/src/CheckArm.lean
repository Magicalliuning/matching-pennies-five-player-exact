import ArmNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms ArmVariance.outer
#print axioms ArmVariance.variance
#print axioms ArmVariance.eliminate
#print axioms ArmVariance.complete
#print axioms ArmVariance.point
#print axioms ArmVariance.weighted
#print axioms ArmVariance.loss_algebra
#print axioms ArmVariance.loss
#print axioms ArmVariance.extreme
#print axioms Residual.arms
#print axioms Residual.arm_iff
#print axioms Residual.seven_arm_iff
#check ArmVariance.extreme
#check ArmVariance.variance
#check Residual.seven_arm_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ ArmCounter j := seven_arm_iff
example {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    ArmCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := arm_iff hj he
