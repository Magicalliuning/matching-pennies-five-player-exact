import OrderedSeven
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Bundles.Ordered.harris
#print axioms Bundles.Ordered.cover
#print axioms Bundles.Ordered.improve
#print axioms Bundles.Ordered.comparable
#print axioms Bundles.Ordered.choose_mono
#print axioms Bundles.Ordered.block
#print axioms Bundles.Ordered.pair_forms
#print axioms Bundles.Ordered.pair
#print axioms Bundles.Ordered.same_mono
#print axioms Bundles.Ordered.pin_mono
#print axioms Bundles.Ordered.run
#print axioms Bundles.Ordered.realize
#print axioms Seven.Sync.seven_blocked
#print axioms Seven.Sync.reduced_column
#print axioms Seven.Sync.five_blocked
#check Bundles.Ordered.comparable
#check Bundles.Ordered.block
#check Bundles.Ordered.pair
#check Bundles.Ordered.realize
#check Seven.Sync.seven_blocked
#check Seven.Sync.five_blocked
example {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → BinaryReduction.I)
    (F G : (ι → Bool) → ℝ) (hf : Monotone F) :
    ∃ (x y : ι → Bool) (a : BinaryReduction.I), y≤x ∧
      Bundles.avg p F ≤ (a:ℝ)*F x+(1-(a:ℝ))*F y ∧
      Bundles.avg p G ≤ (a:ℝ)*G x+(1-(a:ℝ))*G y :=
  Bundles.Ordered.comparable p F G hf
