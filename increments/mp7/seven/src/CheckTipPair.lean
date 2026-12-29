import TipNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms Clash.mass_pin
#print axioms Clash.star_joint
#print axioms Clash.all_inputs
#print axioms TipPair.uniform
#print axioms TipPair.columns
#print axioms TipPair.trade
#print axioms TipPair.bridge
#print axioms TipPair.single
#print axioms TipPair.product_bounds
#print axioms TipPair.small_product
#print axioms TipPair.interval
#print axioms TipPair.star_pay
#print axioms TipPair.bounds
#print axioms Residual.pair_iff
#print axioms Residual.seven_pair_iff
#check Seven.TipPair.interval
#check Seven.TipPair.trade
#check Seven.Residual.seven_pair_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ PairCounter j := seven_pair_iff
example {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    PairCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := pair_iff hj he
