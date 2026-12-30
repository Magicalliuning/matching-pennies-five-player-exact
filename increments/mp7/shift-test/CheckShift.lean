import ShiftAll
import BundleLift
import RoutesAll
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction Bundles Bundles.Eight
#print axioms Bundles.move_mass
#print axioms Bundles.pair_compare
#print axioms Bundles.moves_le
#print axioms Bundles.Eight.stable
#print axioms Bundles.Eight.accepts_moves
#print axioms Bundles.Eight.via_order
#print axioms Bundles.Eight.dichotomy
#print axioms Bundles.Eight.p37_order
#print axioms Bundles.Eight.p58_order
#print axioms Bundles.Eight.p62_order
#print axioms Bundles.Eight.p97_order
#print axioms Bundles.Eight.p116_order
#print axioms Bundles.Eight.p140_order
#print axioms Bundles.Eight.p193_order
#print axioms Bundles.Eight.p255_order
#print axioms Bundles.Eight.p277_order
#print axioms Bundles.Eight.p280_order
#print axioms Bundles.Eight.p283_order
#print axioms Bundles.Eight.p286_order
#print axioms Bundles.Eight.p320_order
#print axioms Bundles.Eight.p325_order
#print axioms Bundles.Eight.p332_order
#print axioms Bundles.Eight.p365_order
#print axioms Bundles.Eight.p379_order
#print axioms Bundles.Eight.p387_order
#print axioms Bundles.Eight.p388_order
#print axioms Bundles.Eight.p391_order
#print axioms Bundles.Eight.m56_order
#print axioms Bundles.Eight.m68_order
#print axioms Bundles.Eight.m76_order
#print axioms Bundles.Eight.m79_order
#print axioms Bundles.Eight.m96_order
#print axioms Bundles.Eight.m105_order
#print axioms Bundles.Eight.m106_order
#print axioms Bundles.Eight.m109_order
#print axioms Bundles.Eight.m110_order
#print axioms Bundles.Eight.m125_order
#print axioms Bundles.Eight.m138_order
#print axioms Bundles.Eight.m141_order
#print axioms Bundles.Eight.m157_order
#print axioms Bundles.Eight.m174_order
#print axioms Bundles.Eight.m175_order
#print axioms Bundles.Eight.m178_order
#print axioms Bundles.Eight.m182_order
#print axioms Bundles.Eight.m198_order
#print axioms Bundles.Eight.m202_order
#print axioms Bundles.Eight.m203_order
#print axioms Bundles.Eight.m204_order
#print axioms Bundles.Eight.m205_order
#print axioms Bundles.Eight.m206_order
#print axioms Bundles.Eight.m207_order
#print axioms Bundles.Eight.m208_order
#print axioms Bundles.Eight.m209_order
#print axioms Bundles.Eight.m210_order
#print axioms Bundles.Eight.m211_order
#print axioms Bundles.Eight.m213_order
#print axioms Bundles.Eight.m226_order
#print axioms Bundles.Eight.m227_order
#print axioms Bundles.Eight.m230_order
#print axioms Bundles.Eight.m231_order
#print axioms Bundles.Eight.m232_order
#print axioms Bundles.Eight.m234_order
#print axioms Bundles.Eight.m235_order
#print axioms Bundles.Eight.m236_order
#print axioms Bundles.Eight.m237_order
#print axioms Bundles.Eight.m238_order
#print axioms Bundles.Eight.m258_order
#print axioms Bundles.Eight.m265_order
#print axioms Bundles.Eight.m269_order
#print axioms Bundles.Eight.m278_order
#print axioms Bundles.Eight.m288_order
#print axioms Bundles.Eight.m290_order
#print axioms Bundles.Eight.m309_order
#print axioms Bundles.Eight.m310_order
#print axioms Bundles.Eight.m334_order
#print axioms Bundles.Eight.m335_order
#print axioms Bundles.Eight.m336_order
#print axioms Bundles.Eight.m375_order
#print axioms Bundles.Eight.m384_order
#print axioms Bundles.Eight.m396_order
#print axioms Bundles.Eight.m400_order
#print axioms Bundles.Eight.m413_order
#print axioms Bundles.Eight.m416_order
#print axioms Bundles.Eight.m435_order
#print axioms Bundles.Eight.m458_order
#print axioms Bundles.Eight.m459_order
#print axioms Bundles.Eight.m467_order
#print axioms Bundles.Eight.m472_order
#print axioms Bundles.Eight.m506_order
#print axioms Bundles.Eight.m508_order
#print axioms Bundles.Eight.m521_order
#print axioms Bundles.Eight.m523_order
#print axioms Bundles.Eight.m535_order
#print axioms Bundles.Eight.m557_order
#print axioms Bundles.Eight.m576_order
#print axioms Bundles.Eight.m584_order
#print axioms Bundles.Eight.m586_order
#print axioms Bundles.Eight.m587_order
#print axioms Bundles.Eight.m594_order
#print axioms Bundles.Eight.m598_order
#print axioms Bundles.Eight.m599_order
#print axioms Bundles.Eight.m622_order
#print axioms Bundles.Eight.m624_order
#print axioms Bundles.Eight.m632_order
#print axioms Bundles.Eight.m665_order
#print axioms Bundles.Eight.m692_order
#print axioms Bundles.Eight.m743_order
#print axioms Bundles.Eight.m763_order
#print axioms Bundles.Eight.pathShiftAll
#print axioms Bundles.Eight.matchingShiftAll
#check Bundles.Eight.dichotomy
#check Bundles.Eight.pathShiftAll
#check Bundles.Eight.matchingShiftAll
example : (pathCases ++ pathShift).length=38 ∧ (matchingCases ++ matchingShift).length=117 := by decide
example {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)} {w : ℝ}
    {G : List Gate} (hG : G∈pathCases ++ pathShift ∨ G∈matchingCases ++ matchingShift)
    (e : Fin 8 → Die 7) (he : Function.Injective e)
    (h : Includes p t S e G) (a : I)
    (hw : IsGreatest (groupPairsValues 2) w) :
    min ((a:ℝ)*SignedPair.col p t S true) ((1-(a:ℝ))*SignedPair.col p t S false)≤w := by
  have hB : Bounded G := by
    simp only [List.mem_append] at hG
    exact hG.elim (fun h' => h'.elim (path_all G) (pathShiftAll G))
      (fun h' => h'.elim (matching_all G) (matchingShiftAll G))
  simpa only [Information.floorPay,pow_one] using lifted (k:=1) he h hB a hw
