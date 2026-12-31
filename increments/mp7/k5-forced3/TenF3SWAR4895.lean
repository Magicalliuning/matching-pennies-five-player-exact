import TenSWARSub
import TenF3Extra

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4895

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t4895 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private def H4895 : ℕ := 0xa800a800a0000000a8008800a0000000a000a000a00000000000000000000000a0008000a00000008000800080000000a000800000000000000000000000000088000000000000008800000000000000800000000000000000000000000000008000000000000000800000000000000080000000000000000000000000000000
private def T4895 : ℕ := 0x10300000000000000000000000300000303000000030000010300030003000301030000000300001113000300030013131300000000000000000000000000000103000000000000000000000303000003030000010300000103000301030103010300000103000011330003030333333333

private lemma H4895_eq : assemble ten t4895.rows true = H4895 := by decide
private lemma T4895_eq : assemble ten t4895.rows false = T4895 := by decide

private def symOrds_4895 : List (Idx × Idx) := []

private def ord9_4895 : List Ord9Step := [
  { u := 1, l := 0, fH := true, fT := false, P := (.merge 4 9 (.wire 2 2 24 24 420) (.wire 2 2 552 420 909) (.wire 2 2 552 552 452) (.wire 2 2 56 420 468) (.wire 2 2 56 420 413)) },
  { u := 1, l := 2, fH := true, fT := false, P := (.merge 4 5 (.merge 4 8 (.wire 16 16 134 201 519) (.wire 0 0 0 0 0) (.wire 8 8 6 258 324) (.wire 2 2 24 84 201) (.wire 16 16 6 6 201)) (.merge 2 5 (.wire 4 4 322 139 201) (.wire 2 2 552 201 480) (.wire 32 32 130 130 513) (.wire 0 0 0 0 0) (.wire 6 520 520 322 452)) (.wire 258 38 552 201 452) (.wire 2 2 536 201 468) (.merge 2 6 (.wire 6 386 388 536 536) (.wire 2 2 536 201 464) (.wire 0 0 0 0 0) (.wire 6 137 274 388 536) (.wire 6 9 9 258 276))) },
  { u := 1, l := 3, fH := true, fT := false, P := (.merge 2 5 (.wire 2 2 4 4 473) (.wire 2 2 137 416 568) (.wire 2 2 416 545 713) (.wire 2 2 388 212 856) (.wire 2 2 388 540 856)) },
  { u := 1, l := 8, fH := false, fT := true, P := (.merge 1 4 (.merge 0 6 (.wire 9 9 258 38 420) (.wire 0 0 0 0 0) (.wire 258 38 200 200 804) (.wire 2 2 137 388 805) (.wire 9 9 258 38 420)) (.wire 336 517 201 420 568) (.wire 260 260 201 240 568) (.merge 1 6 (.wire 2 2 292 552 773) (.wire 256 256 36 36 73) (.wire 260 260 224 552 201) (.wire 137 162 262 552 773) (.wire 9 9 258 38 292)) (.wire 322 552 201 420 519)) },
  { u := 2, l := 0, fH := true, fT := false, P := (.merge 3 7 (.merge 0 5 (.wire 5 9 12 338 338) (.wire 2 2 12 36 296) (.wire 8 8 518 548 338) (.wire 9 12 517 338 338) (.wire 4 4 11 265 338)) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 4 4 560 560 195) (.wire 0 0 0 0 0) (.wire 193 416 515 560 338) (.wire 67 164 193 530 560) (.wire 4 4 82 560 195)) (.wire 73 292 338 519 568) (.wire 4 4 11 297 338)) },
  { u := 2, l := 3, fH := true, fT := false, P := (.merge 3 7 (.wire 9 12 338 338 549) (.wire 2 2 36 132 416) (.wire 193 560 338 420 519) (.wire 73 292 338 519 568) (.wire 4 4 11 297 338)) },
  { u := 2, l := 9, fH := true, fT := false, P := (.merge 3 7 (.merge 2 5 (.wire 4 4 9 9 338) (.wire 2 2 9 9 272) (.wire 8 8 515 545 338) (.wire 9 12 517 338 338) (.wire 6 9 9 276 338)) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 4 4 193 193 562) (.wire 2 2 48 48 129) (.wire 193 416 515 560 338) (.wire 67 164 193 530 560) (.wire 6 20 193 193 562)) (.wire 73 292 338 519 568) (.wire 6 9 9 276 338)) },
  { u := 4, l := 0, fH := true, fT := false, P := (.merge 0 1 (.merge 4 6 (.wire 16 16 261 420 553) (.wire 0 0 0 0 0) (.wire 65 257 552 552 452) (.wire 1 1 404 420 568) (.wire 16 16 257 37 420)) (.wire 38 322 536 536 420) (.wire 200 518 338 420 568) (.merge 0 6 (.wire 9 17 536 420 420) (.wire 36 36 80 272 320) (.wire 516 516 200 336 440) (.wire 132 260 272 137 536) (.wire 16 16 265 45 420)) (.wire 0 0 0 0 0)) },
  { u := 4, l := 6, fH := false, fT := true, P := (.merge 4 8 (.merge 2 5 (.wire 4 4 18 18 201) (.wire 2 2 16 16 137) (.wire 18 18 545 201 744) (.wire 16 16 517 201 716) (.wire 6 18 20 201 201)) (.wire 322 552 201 420 519) (.merge 0 9 (.wire 9 9 322 198 420) (.wire 0 0 0 0 0) (.wire 200 322 518 552 420) (.wire 2 2 41 41 452) (.wire 9 9 322 198 420)) (.merge 0 9 (.wire 5 82 82 164 169) (.wire 0 0 0 0 0) (.wire 82 164 200 518 568) (.wire 2 2 36 36 201) (.wire 5 74 82 164 57)) (.wire 6 6 201 240 568)) },
  { u := 5, l := 0, fH := true, fT := false, P := (.merge 0 7 (.merge 0 2 (.wire 1 1 338 554 568) (.wire 36 36 80 272 320) (.wire 8 8 6 292 338) (.wire 2 2 9 289 568) (.wire 32 32 257 81 338)) (.wire 36 388 536 552 338) (.wire 200 518 338 420 568) (.merge 0 9 (.wire 5 36 41 338 338) (.wire 36 36 80 272 320) (.wire 36 72 518 338 568) (.wire 2 2 36 36 80) (.wire 36 40 261 89 338)) (.wire 6 292 338 537 553)) },
  { u := 5, l := 2, fH := false, fT := true, P := (.merge 4 8 (.merge 2 5 (.wire 4 4 18 18 201) (.wire 2 2 16 16 137) (.wire 18 18 545 552 201) (.wire 16 16 517 524 201) (.wire 6 18 20 201 201)) (.merge 1 6 (.wire 2 2 420 553 653) (.wire 36 260 320 73 553) (.wire 0 0 0 0 0) (.wire 2 2 137 420 553) (.wire 9 9 258 38 292)) (.merge 1 9 (.wire 2 2 268 201 420) (.wire 12 320 320 520 517) (.wire 0 0 0 0 0) (.wire 2 2 268 292 201) (.wire 8 8 7 261 322)) (.wire 82 164 201 538 549) (.wire 6 6 201 240 568)) },
  { u := 5, l := 9, fH := false, fT := true, P := (.merge 4 8 (.wire 18 518 532 201 201) (.wire 322 552 39 201 900) (.wire 322 518 552 201 421) (.wire 82 518 165 201 568) (.wire 6 6 201 568 720)) },
  { u := 7, l := 0, fH := false, fT := true, P := (.merge 6 8 (.wire 66 7 69 568 568) (.wire 137 274 293 568 646) (.wire 9 9 274 54 932) (.wire 5 82 75 568 676) (.wire 6 6 49 201 568)) },
  { u := 7, l := 3, fH := false, fT := true, P := (.merge 4 8 (.merge 2 5 (.wire 4 4 18 18 201) (.wire 2 2 16 16 137) (.wire 8 8 18 18 545) (.wire 16 16 12 517 201) (.wire 6 18 20 201 201)) (.merge 1 6 (.wire 2 2 552 141 932) (.wire 12 36 320 320 552) (.wire 0 0 0 0 0) (.wire 2 2 137 552 932) (.wire 9 9 258 38 292)) (.merge 1 7 (.wire 66 66 268 552 805) (.wire 12 320 320 520 517) (.wire 0 0 0 0 0) (.wire 64 64 12 292 296) (.wire 9 9 322 518 804)) (.merge 1 4 (.wire 2 2 12 201 549) (.wire 12 80 80 517 681) (.wire 0 0 0 0 0) (.wire 2 2 12 36 552) (.wire 12 66 66 552 549)) (.wire 6 6 56 201 752)) },
  { u := 7, l := 9, fH := false, fT := true, P := (.merge 2 5 (.wire 4 4 338 523 729) (.wire 2 2 169 816 665) (.wire 514 544 201 338 417) (.merge 0 7 (.wire 5 516 521 338 338) (.wire 0 0 0 0 0) (.wire 516 520 388 216 338) (.wire 80 80 260 260 521) (.wire 5 516 521 338 338)) (.merge 2 7 (.wire 4 4 522 536 338) (.wire 2 2 137 137 784) (.wire 0 0 0 0 0) (.wire 4 4 73 522 338) (.wire 6 9 9 338 788))) },
  { u := 8, l := 0, fH := true, fT := false, P := (.merge 0 7 (.merge 2 5 (.wire 4 4 329 338 539) (.wire 2 2 9 289 568) (.wire 256 256 33 83 568) (.wire 5 9 260 272 536) (.wire 6 6 321 321 536)) (.wire 260 82 164 322 568) (.wire 200 262 518 568 496) (.wire 260 320 549 568 91) (.merge 0 3 (.wire 1 1 6 6 304) (.wire 4 4 82 304 322) (.wire 8 8 6 6 304) (.wire 0 0 0 0 0) (.wire 5 6 304 560 323))) }
]

private def allOrds_4895 : List (Idx × Idx) := [(1, 0), (1, 2), (1, 3), (1, 8), (2, 0), (2, 3), (2, 9), (4, 0), (4, 6), (5, 0), (5, 2), (5, 9), (7, 0), (7, 3), (7, 9), (8, 0)]

private lemma allOrds_4895_eq :
    symOrds_4895 ++ ord9_4895.map (fun s => (s.u, s.l)) = allOrds_4895 := rfl

private def faces_4895 : List K3K2Face := [
  
]

private lemma hdom_4895 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H4895) = Bundles.avg q (Bundles.ind ∘ read H4895) ∧
      Bundles.avg q' (Bundles.ind ∘ read T4895) = Bundles.avg q (Bundles.ind ∘ read T4895) ∧
      ∀ s ∈ symOrds_4895, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_4895 : ord9_4895.all (checkOrd9 t4895) = true := by decide

private lemma hfaces_4895 : faces_4895.all (checkFaceSub H4895 T4895) = true := by decide

private def ptree_0 : SWARTree :=
  (.split 4 (.split 7 (.split 6 (.leafHT 0 false 336) (.split 8 (.split 4 (.split 0 (.split 2 (.leafHT 0 false 0) (.pruneOrd 2 0)) (.leafHT 0 false 0)) (.split 0 (.split 2 (.leafHT 0 false 0) (.pruneOrd 2 0)) (.leafHT 0 false 0))) (.split 1 (.split 3 (.leafHT 0 false 0) (.split 7 (.split 9 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 32) (.leafHT 1 true 32))) (.leafHT 0 false 0))) (.leafHT 0 false 0)))) (.leafHT 0 false 93)) (.split 6 (.pruneOrd 4 6) (.split 7 (.split 8 (.split 2 (.leafHT 0 false 0) (.split 0 (.pruneOrd 2 0) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0)))) (.leafHT 0 false 160)) (.leafHT 1 true 256))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_0 :
    checkChild allOrds_4895 faces_4895 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H4895 T4895) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML H4895) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML T4895) [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5 false ptree_0 = true := by decide
private def pcut_1 : SWARCut :=
  (.split 3 (.done (.split 2 (.split 5 (.split 7 (.leafHT 0 false 592) (.pruneOrd 7 3)) (.pruneOrd 5 2)) (.pruneOrd 2 3))) (.split 2 (.done (.split 5 (.split 9 (.leafHT 1 false 206) (.split 4 (.split 6 (.split 7 (.leafHT 0 false 88) (.split 8 (.leafHT 0 false 0) (.split 6 (.split 4 (.split 1 (.leafHT 0 false 0) (.split 2 (.pruneOrd 1 2) (.leafHT 0 false 0))) (.pruneOrd 4 6)) (.leafHT 0 false 0)))) (.leafHT 0 false 27)) (.split 6 (.pruneOrd 4 6) (.leafHT 0 false 145)))) (.pruneOrd 5 2))) (.split 9 (.done (.pruneOrd 2 9)) (.split 5 (.hole ptree_0) (.done (.split 6 (.split 4 (.split 0 (.leafHT 0 false 0) (.split 2 (.split 5 (.leafHT 0 false 384) (.pruneOrd 5 2)) (.leafHT 0 false 0))) (.pruneOrd 4 6)) (.split 4 (.split 8 (.split 9 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 19) (.leafHT 1 true 18))) (.leafHT 0 false 122)) (.leafHT 1 true 256))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_1 :
    checkCutNonHoles allOrds_4895 faces_4895 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H4895 T4895) [(0, true), (1, false)])
      (walkML (initML H4895) [(0, true), (1, false)])
      (walkML (initML T4895) [(0, true), (1, false)]) pcut_1 = true := by decide
private lemma ok_1 :
    checkChild allOrds_4895 faces_4895 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H4895 T4895) [(0, true)])
      (walkML (initML H4895) [(0, true)])
      (walkML (initML T4895) [(0, true)]) 1 false pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_0, trivial⟩⟩⟩⟩)
private def pcut_2 : SWARCut :=
  (.split 0 (.done (.split 1 (.split 2 (.leafHT 1 false 504) (.pruneOrd 2 0)) (.pruneOrd 1 0))) (.split 1 (.hole pcut_1.toTree) (.done (.split 2 (.pruneOrd 1 2) (.split 8 (.pruneOrd 1 8) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 248)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_2 :
    checkCutNonHoles allOrds_4895 faces_4895 rootBox 0 (mulMask 10 H4895 T4895) (initML H4895) (initML T4895) pcut_2 = true := by decide
private lemma ok_root :
    checkSWAR H4895 T4895 allOrds_4895 faces_4895 pcut_2.toTree = true :=
  checkSWAR_of_cut pcut_2 non_2 ⟨trivial, ⟨ok_1, trivial⟩⟩

theorem t4895_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t4895) : False := by
  apply swar_sub_impossible (symOrds := symOrds_4895) (ord9Steps := ord9_4895)
    (faces := faces_4895) (tr := pcut_2.toTree) ht hr hn h11 hp
  · intro q
    rw [H4895_eq, T4895_eq]
    exact hdom_4895 q
  · exact hord9_4895
  · rw [H4895_eq, T4895_eq]
    exact hfaces_4895
  · rw [H4895_eq, T4895_eq, allOrds_4895_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4895
