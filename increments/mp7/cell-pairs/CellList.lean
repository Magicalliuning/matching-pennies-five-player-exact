import CellAll
import RoutesAll
import ShiftAll
import BundleLift

/-! A list theorem. No assumption of exhaustiveness of the search is used. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I Table)

def paths := pathCases ++ pathShift ++ pathCells
def matchings := matchingCases ++ matchingShift ++ matchingCells
def boards := paths ++ matchings

set_option maxRecDepth 5000 in
theorem sizes : paths.length=76 ∧ matchings.length=190 ∧ boards.length=266 := by decide

def rowCode (L : List Gate) : ℕ := L.foldr (fun g t => g.table+65536*t) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem distinct : boards.Nodup := by
  apply List.Nodup.of_map rowCode
  decide

theorem certified (G : List Gate) (h : G∈boards) : Bounded G := by
  simp only [boards,paths,matchings,List.mem_append] at h
  rcases h with ((h|h)|h)|((h|h)|h)
  · exact path_all G h
  · exact pathShiftAll G h
  · exact pathCellsAll G h
  · exact matching_all G h
  · exact matchingShiftAll G h
  · exact matchingCellsAll G h

theorem covered {n k : ℕ} {p : Die n → I} {t : Table n} {S : Finset (Fin n)} {w : ℝ}
    {e : Fin 8 → Die n} {G : List Gate} (he : Function.Injective e)
    (hg : Includes p t S e G) (hc : G∈boards)
    (a : I) (hn : n=S.card+2*k) (hs : S.card=5)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w) :
    Information.floorPay p t S k a ≤ w := by
  rw [show (n-3)/2=k+1 by omega] at hw
  exact lifted he hg (certified G hc) a hw

theorem covered_seven {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)} {w : ℝ}
    {G : List Gate} (hG : G∈boards) (e : Fin 8 → Die 7) (he : Function.Injective e)
    (h : Includes p t S e G) (a : I) (hw : IsGreatest (groupPairsValues 2) w) :
    min ((a:ℝ)*SignedPair.col p t S true) ((1-(a:ℝ))*SignedPair.col p t S false)≤w := by
  simpa only [Information.floorPay,pow_one] using lifted (k:=1) he h (certified G hG) a hw

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
