import BundleLift
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction Bundles Bundles.Eight
#print axioms Bundles.Uses.indep
#print axioms Bundles.tri_mean
#print axioms Bundles.trade
#print axioms Bundles.bundle_bound
#print axioms Bundles.projected
#print axioms Bundles.Eight.sound
#print axioms Bundles.Eight.p144_bound
#print axioms Bundles.Eight.p181_bound
#print axioms Bundles.Eight.p206_bound
#print axioms Bundles.Eight.p217_bound
#print axioms Bundles.Eight.p266_bound
#print axioms Bundles.Eight.p398_bound
#print axioms Bundles.Eight.m497_bound
#print axioms Bundles.Eight.seven_tests
#print axioms Bundles.fibre
#print axioms Bundles.image_average
#print axioms Bundles.Eight.lifted
#print axioms Bundles.Eight.seven_cases
#check Bundles.projected
#check Bundles.Eight.seven_cases
#check Bundles.Eight.seven_tests
example {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)} {w : ℝ}
    (e : Fin 8 → Die 7) (he : Function.Injective e)
    (h : Includes p t S e m497) (a : I) (_hs : S.card=5)
    (hw : IsGreatest (groupPairsValues 2) w) :
    min ((a:ℝ)*SignedPair.col p t S true) ((1-(a:ℝ))*SignedPair.col p t S false)≤w := by
  have hu := lifted (k:=1) he h m497_bound a hw
  simpa only [Information.floorPay,pow_one] using hu
