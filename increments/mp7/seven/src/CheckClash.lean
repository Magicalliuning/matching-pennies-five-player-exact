import ClashNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms Clash.cap
#print axioms Clash.triple
#print axioms Clash.pin_cost
#print axioms Clash.large
#print axioms Clash.retain
#print axioms Clash.pin_floor
#print axioms Clash.product
#print axioms Clash.low_trigger
#print axioms Clash.guards
#print axioms Residual.pin_iff
#print axioms Residual.seven_pin_iff
#check Clash.product
#check Clash.pin_floor
#check Residual.seven_pin_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ PinCounter j := seven_pin_iff
example {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    PinCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := pin_iff hj he
