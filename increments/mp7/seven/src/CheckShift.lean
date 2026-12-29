import ShiftBound
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Shift.poly_gap
#print axioms Seven.Shift.poly_potential
#print axioms Seven.Shift.amplify_new
#print axioms Seven.Shift.Sep.leg_cost
#print axioms Seven.Shift.Sep.gain
#print axioms Seven.Shift.small_leg
#print axioms Seven.Shift.leg_lift
#print axioms Seven.Shift.low_cap
#print axioms Seven.Packing.directed
#print axioms Seven.product_57
#print axioms Seven.measurable_57
#print axioms Seven.value_57
#print axioms Seven.interval57
#check Seven.measurable_57
#check Seven.interval57
example (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128*(probAllHeads f*probAllTails f)≤57/80 := Seven.measurable_57 f hf
example : 69549009835414900077725332562511/(10:ℝ)^33 < value 7 ∧
    value 7 < 74609/1000000 := Seven.interval57
