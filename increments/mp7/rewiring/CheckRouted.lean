import BundleLift
import RoutesAll
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction Bundles Bundles.Eight
#print axioms Bundles.two_strict
#print axioms Bundles.two_patterns
#print axioms Bundles.refresh
#print axioms Bundles.section_mean
#print axioms Bundles.step
#print axioms Bundles.compress
#print axioms Bundles.compress_all
#print axioms Bundles.rewire
#print axioms Bundles.realize
#print axioms Bundles.seven_links
#print axioms Bundles.rewire_five
#print axioms Bundles.Eight.routing
#print axioms Bundles.Eight.routed
#print axioms Bundles.Eight.p13_rewired
#print axioms Bundles.Eight.p20_rewired
#print axioms Bundles.Eight.p24_rewired
#print axioms Bundles.Eight.p33_rewired
#print axioms Bundles.Eight.p43_rewired
#print axioms Bundles.Eight.p46_rewired
#print axioms Bundles.Eight.p55_rewired
#print axioms Bundles.Eight.p144_rewired
#print axioms Bundles.Eight.p181_rewired
#print axioms Bundles.Eight.p192_rewired
#print axioms Bundles.Eight.p206_rewired
#print axioms Bundles.Eight.p217_rewired
#print axioms Bundles.Eight.p234_rewired
#print axioms Bundles.Eight.p242_rewired
#print axioms Bundles.Eight.p266_rewired
#print axioms Bundles.Eight.p290_rewired
#print axioms Bundles.Eight.p361_rewired
#print axioms Bundles.Eight.p398_rewired
#print axioms Bundles.Eight.m38_rewired
#print axioms Bundles.Eight.m108_rewired
#print axioms Bundles.Eight.m124_rewired
#print axioms Bundles.Eight.m126_rewired
#print axioms Bundles.Eight.m212_rewired
#print axioms Bundles.Eight.m222_rewired
#print axioms Bundles.Eight.m233_rewired
#print axioms Bundles.Eight.m264_rewired
#print axioms Bundles.Eight.m292_rewired
#print axioms Bundles.Eight.m312_rewired
#print axioms Bundles.Eight.m314_rewired
#print axioms Bundles.Eight.m338_rewired
#print axioms Bundles.Eight.m353_rewired
#print axioms Bundles.Eight.m387_rewired
#print axioms Bundles.Eight.m419_rewired
#print axioms Bundles.Eight.m420_rewired
#print axioms Bundles.Eight.m422_rewired
#print axioms Bundles.Eight.m434_rewired
#print axioms Bundles.Eight.m497_rewired
#print axioms Bundles.Eight.m509_rewired
#print axioms Bundles.Eight.m522_rewired
#print axioms Bundles.Eight.m524_rewired
#print axioms Bundles.Eight.m539_rewired
#print axioms Bundles.Eight.m540_rewired
#print axioms Bundles.Eight.m556_rewired
#print axioms Bundles.Eight.m560_rewired
#print axioms Bundles.Eight.m574_rewired
#print axioms Bundles.Eight.m585_rewired
#print axioms Bundles.Eight.m589_rewired
#print axioms Bundles.Eight.m623_rewired
#print axioms Bundles.Eight.m647_rewired
#print axioms Bundles.Eight.m663_rewired
#print axioms Bundles.Eight.m703_rewired
#print axioms Bundles.Eight.m712_rewired
#print axioms Bundles.Eight.m739_rewired
#print axioms Bundles.Eight.m744_rewired
#print axioms Bundles.Eight.path_all
#print axioms Bundles.Eight.matching_all
#check Bundles.rewire
#check Bundles.realize
#check Bundles.seven_links
#check Bundles.rewire_five
#check Bundles.Eight.path_all
#check Bundles.Eight.matching_all
example : pathCases.length=18 ∧ matchingCases.length=36 := by decide
example {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)} {w : ℝ}
    {G : List Gate} (hG : G∈pathCases ∨ G∈matchingCases)
    (e : Fin 8 → Die 7) (he : Function.Injective e)
    (h : Includes p t S e G) (a : I)
    (hw : IsGreatest (groupPairsValues 2) w) :
    min ((a:ℝ)*SignedPair.col p t S true) ((1-(a:ℝ))*SignedPair.col p t S false)≤w := by
  have hB : Bounded G := hG.elim (path_all G) (matching_all G)
  simpa only [Information.floorPay,pow_one] using lifted (k:=1) he h hB a hw
