import Global72
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Overlap.poly_gap
#print axioms Seven.Overlap.low_cap
#print axioms Seven.Rising.intersect
#print axioms Seven.Rising.two
#print axioms Seven.Triangle.first_cap
#print axioms Seven.Overlap.Sep.leg_cost
#print axioms Seven.Overlap.Sep.left_small
#print axioms Seven.Overlap.small_leg
#print axioms Seven.Overlap.leg_lift
#print axioms Seven.Wide.price_valid
#print axioms Seven.Quartic.verified
#print axioms Seven.Quartic.control
#print axioms Seven.Quartic.structured
#print axioms Seven.Quartic.two_duos
#print axioms Seven.Triangle.active_wedge
#print axioms Seven.Triangle.active_fork
#print axioms Seven.product_715
#print axioms Seven.measurable_715
#print axioms Seven.value_715
#print axioms Seven.interval715
#check Seven.measurable_715
#check Seven.interval715
example (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128*(probAllHeads f*probAllTails f)≤143/200 :=
  Seven.measurable_715 f hf
example : 69549009835414900077725332562511/(10:ℝ)^33 < value 7 ∧
    value 7 < 747392/10000000 := Seven.interval715
