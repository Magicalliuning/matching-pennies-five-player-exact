import HalfBound
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Half.poly_gap
#print axioms Seven.Half.left_gain
#print axioms Seven.Half.right_gain
#print axioms Seven.Half.Sep.neg_bound
#print axioms Seven.Half.Sep.size
#print axioms Seven.Half.leg_lift
#print axioms Seven.Half.verified
#print axioms Seven.Half.grid
#print axioms Seven.Half.near
#print axioms Seven.Half.two_impact
#print axioms Seven.Half.Leg.tail
#print axioms Seven.Half.tail_product
#print axioms Seven.Half.secant
#print axioms Seven.Half.merge
#print axioms Seven.Half.product
#print axioms Seven.Half.tight_lift
#print axioms Seven.Half.low_cap
#print axioms Seven.Packing.directed
#print axioms Seven.product_half
#print axioms Seven.measurable_half
#print axioms Seven.value_half
#print axioms Seven.interval_half
#check Seven.measurable_half
#check Seven.value_half
#check Seven.interval_half
example (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    (128*(probAllHeads f*probAllTails f))^2 ≤ 1/2 := Seven.measurable_half f hf
example : 32768*(value 7)^4 ≤ 1 := Seven.value_half
example : 69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧
    value 7 < 743254447/10000000000 := Seven.interval_half
