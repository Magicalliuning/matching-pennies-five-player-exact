import Global72
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Overlap.poly_gap
#print axioms Seven.Overlap.low_cap
#print axioms Seven.Rising.intersect
#print axioms Seven.Rising.two
#print axioms Seven.Triangle.first_cap
#print axioms Seven.Rising.core_large
#print axioms Seven.Triangle.active_wedge
#print axioms Seven.Triangle.active_fork
#print axioms Seven.product_1439
#print axioms Seven.measurable_1439
#print axioms Seven.value_1439
#print axioms Seven.interval1439
#check Seven.measurable_1439
#check Seven.interval1439
example (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128*(probAllHeads f*probAllTails f)≤1439/2000 :=
  Seven.measurable_1439 f hf
example : 69549009835414900077725332562511/(10:ℝ)^33 < value 7 ∧
    value 7 < 74974/1000000 := Seven.interval1439
