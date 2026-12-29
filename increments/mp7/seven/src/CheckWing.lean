import WingNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms Seven.Pool.optimum
#print axioms Seven.Pool.test_iff
#print axioms Seven.Pool.cut_low
#print axioms Seven.Pool.threshold
#print axioms Seven.Pool.price_iff
#print axioms Seven.Pool.ladder_iff
#print axioms Seven.Pool.pooled
#print axioms Seven.Pool.necessary
#print axioms Seven.Pool.improve
#print axioms Seven.Residual.wing_iff
#print axioms Seven.Residual.seven_wing_iff
#check Seven.Pool.ladder_iff
#check Seven.Residual.seven_wing_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ WingCounter j := seven_wing_iff
example (p : Bias) (t : Tab) {v : ℝ} (hv : 0<v) (h : ¬ Pool.Checks p t v) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧ v<min (probAllHeads f) (probAllTails f) :=
  Pool.improve hv h
