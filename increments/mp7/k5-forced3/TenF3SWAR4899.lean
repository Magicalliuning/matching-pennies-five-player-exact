import TenSWARSub
import TenF3Extra

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4899

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t4899 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private def H4899 : ℕ := 0xa800a800a0000000a8008800a0000000a000a000a00000000000000000000000a8008800a00000008800880080000000a000800000000000000000000000000088000000000000008800000000000000800000000000000000000000000000008800000000000000880000000000000080000000000000000000000000000000
private def T4899 : ℕ := 0x10300000000000000000000000300000303000000000000010300000000000301030000000300001113000300030013131300000000000000000000000000000103000000000000000000000303000003030000000000000103000000000103010300000103000011330003030333333333

private lemma H4899_eq : assemble ten t4899.rows true = H4899 := by decide
private lemma T4899_eq : assemble ten t4899.rows false = T4899 := by decide

private def symOrds_4899 : List (Idx × Idx) := []

private def ord9_4899 : List Ord9Step := [
  { u := 1, l := 0, fH := true, fT := false, P := (.merge 0 6 (.wire 2 2 141 281 420) (.wire 2 2 336 420 244) (.wire 2 2 200 568 676) (.wire 2 2 164 141 568) (.wire 2 2 180 281 420)) },
  { u := 1, l := 2, fH := true, fT := false, P := (.merge 4 5 (.merge 0 6 (.wire 9 17 24 134 134) (.wire 0 0 0 0 0) (.wire 24 200 208 518 518) (.wire 24 144 137 262 262) (.wire 16 16 9 9 134)) (.merge 2 5 (.wire 4 4 322 139 201) (.wire 2 2 552 201 480) (.wire 32 32 130 130 513) (.wire 0 0 0 0 0) (.wire 6 130 520 520 452)) (.merge 2 7 (.wire 6 68 322 552 552) (.wire 2 2 552 201 480) (.wire 34 192 192 515 545) (.wire 2 2 64 64 296) (.wire 6 9 9 34 356)) (.wire 2 2 536 201 468) (.merge 2 6 (.wire 6 130 132 536 536) (.wire 2 2 536 648 464) (.wire 0 0 0 0 0) (.wire 128 128 6 6 536) (.wire 6 9 9 130 404))) },
  { u := 1, l := 3, fH := true, fT := false, P := (.merge 2 5 (.wire 2 2 4 4 473) (.wire 2 2 160 137 568) (.wire 2 2 416 545 713) (.wire 2 2 388 212 856) (.wire 2 2 132 132 856)) },
  { u := 2, l := 0, fH := true, fT := false, P := (.merge 3 7 (.wire 12 41 338 338 549) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 4 4 560 560 195) (.wire 0 0 0 0 0) (.wire 193 416 515 560 338) (.wire 67 164 530 560 197) (.wire 4 4 82 560 195)) (.wire 73 292 338 519 568) (.wire 4 4 11 41 338)) },
  { u := 2, l := 3, fH := true, fT := false, P := (.merge 3 7 (.wire 9 12 338 338 549) (.wire 2 2 36 132 160) (.wire 193 560 338 420 519) (.wire 73 292 338 519 568) (.wire 4 4 11 41 338)) },
  { u := 4, l := 0, fH := true, fT := false, P := (.merge 0 6 (.merge 3 9 (.wire 24 11 19 420 420) (.wire 0 0 0 0 0) (.wire 3 529 530 420 420) (.wire 2 2 9 9 164) (.wire 24 11 19 420 420)) (.wire 38 164 322 536 536) (.wire 200 518 338 420 568) (.merge 0 3 (.wire 129 164 262 274 561) (.wire 2 2 160 160 536) (.wire 136 164 262 274 568) (.wire 0 0 0 0 0) (.wire 161 262 262 560 657)) (.wire 16 16 267 420 553)) },
  { u := 5, l := 0, fH := true, fT := false, P := (.merge 0 3 (.merge 0 9 (.wire 33 133 164 338 338) (.wire 0 0 0 0 0) (.wire 192 192 38 518 560) (.wire 2 2 49 164 193) (.wire 33 133 164 338 338)) (.wire 36 388 536 536 480) (.wire 164 200 518 338 568) (.wire 0 0 0 0 0) (.merge 0 9 (.wire 33 133 164 338 338) (.wire 36 528 528 388 480) (.wire 192 192 38 518 560) (.wire 2 2 48 48 193) (.wire 32 32 23 338 389))) },
  { u := 6, l := 2, fH := true, fT := false, P := (.merge 2 7 (.wire 4 4 75 338 568) (.merge 1 8 (.wire 2 2 137 240 568) (.wire 80 272 320 137 137) (.wire 0 0 0 0 0) (.wire 2 2 137 240 568) (.wire 18 66 137 224 568)) (.wire 112 416 515 201 794) (.wire 73 292 338 519 568) (.wire 9 9 112 278 326)) },
  { u := 7, l := 0, fH := true, fT := false, P := (.merge 0 6 (.wire 9 134 164 275 568) (.wire 132 132 338 568 874) (.wire 136 164 518 338 568) (.wire 137 164 262 274 568) (.merge 2 7 (.wire 4 4 274 568 811) (.wire 2 2 9 9 160) (.wire 128 128 48 274 297) (.wire 0 0 0 0 0) (.wire 6 48 13 274 297))) },
  { u := 7, l := 3, fH := false, fT := true, P := (.merge 0 7 (.merge 0 9 (.wire 9 37 44 338 338) (.wire 0 0 0 0 0) (.wire 8 8 518 338 564) (.wire 2 2 9 40 49) (.wire 9 37 44 338 338)) (.wire 0 0 0 0 0) (.merge 4 5 (.wire 24 200 208 518 518) (.wire 40 140 322 322 676) (.wire 140 322 322 552 676) (.wire 516 516 200 338 408) (.wire 8 8 6 338 660)) (.wire 73 292 338 519 568) (.merge 0 9 (.wire 9 37 44 338 338) (.wire 0 0 0 0 0) (.wire 8 8 518 338 564) (.wire 2 2 9 9 48) (.wire 9 37 44 338 338))) },
  { u := 8, l := 0, fH := false, fT := true, P := (.merge 6 7 (.wire 65 7 70 568 568) (.wire 19 137 164 568 774) (.wire 1 1 54 282 428) (.wire 5 65 568 804 346) (.wire 6 6 9 49 568)) },
  { u := 8, l := 3, fH := false, fT := true, P := (.merge 0 7 (.merge 2 5 (.wire 4 4 9 90 339) (.wire 2 2 9 33 568) (.wire 1 1 8 8 882) (.wire 5 9 12 850 850) (.wire 1 1 6 6 536)) (.wire 0 0 0 0 0) (.merge 4 5 (.wire 24 200 208 518 518) (.wire 140 164 322 322 552) (.wire 8 8 518 228 450) (.wire 24 516 516 200 466) (.wire 6 132 200 536 338)) (.merge 4 5 (.wire 24 72 80 519 519) (.wire 12 36 552 323 323) (.wire 8 8 64 64 519) (.wire 12 12 80 321 784) (.wire 4 4 72 522 339)) (.wire 6 9 9 36 882)) },
  { u := 8, l := 4, fH := false, fT := true, P := (.merge 6 8 (.wire 66 180 201 519 568) (.wire 137 164 274 519 568) (.wire 9 9 274 54 420) (.wire 82 164 201 519 568) (.merge 4 5 (.wire 16 16 198 201 519) (.wire 66 66 164 552 653) (.wire 0 0 0 0 0) (.wire 16 16 196 517 201) (.wire 6 6 192 192 536))) },
  { u := 8, l := 6, fH := false, fT := true, P := (.merge 4 8 (.wire 18 201 228 519 568) (.wire 164 322 322 552 653) (.wire 322 552 201 420 519) (.wire 82 164 201 519 568) (.merge 4 5 (.wire 16 16 15 198 201) (.wire 66 66 164 552 141) (.wire 0 0 0 0 0) (.wire 16 16 13 196 201) (.wire 6 6 192 192 536))) },
  { u := 8, l := 9, fH := false, fT := true, P := (.merge 0 7 (.merge 1 2 (.wire 2 2 9 561 568) (.wire 5 9 516 592 376) (.wire 0 0 0 0 0) (.wire 2 2 9 33 568) (.wire 1 1 514 544 378)) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 6 6 200 568 752) (.wire 2 2 136 160 568) (.wire 514 544 200 416 330) (.wire 82 164 200 518 568) (.wire 6 6 200 568 752)) (.merge 3 4 (.wire 72 296 518 578 293) (.wire 0 0 0 0 0) (.wire 65 65 518 560 308) (.wire 36 576 73 552 263) (.wire 64 64 514 514 296)) (.wire 6 6 9 9 560)) }
]

private def allOrds_4899 : List (Idx × Idx) := [(1, 0), (1, 2), (1, 3), (2, 0), (2, 3), (4, 0), (5, 0), (6, 2), (7, 0), (7, 3), (8, 0), (8, 3), (8, 4), (8, 6), (8, 9)]

private lemma allOrds_4899_eq :
    symOrds_4899 ++ ord9_4899.map (fun s => (s.u, s.l)) = allOrds_4899 := rfl

private def faces_4899 : List K3K2Face := [
  { bnd := [(0, true), (1, false), (2, true), (3, true), (5, false)], p1 := 6, p2 := 7, p3 := 8, q := 9, dual := true },
  { bnd := [(0, true), (1, false), (3, true), (4, true), (5, false)], p1 := 6, p2 := 7, p3 := 8, q := 9, dual := true }
]

private lemma hdom_4899 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H4899) = Bundles.avg q (Bundles.ind ∘ read H4899) ∧
      Bundles.avg q' (Bundles.ind ∘ read T4899) = Bundles.avg q (Bundles.ind ∘ read T4899) ∧
      ∀ s ∈ symOrds_4899, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_4899 : ord9_4899.all (checkOrd9 t4899) = true := by decide

private lemma hfaces_4899 : faces_4899.all (checkFaceSub H4899 T4899) = true := by decide

private def ptree_0 : SWARTree :=
  (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 5 (.split 6 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 1 (.split 5 (.split 9 (.leafLin 17) (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 6 (.split 8 (.leafHT 0 false 128) (.pruneOrd 8 6)) (.split 7 (.split 8 (.leafHT 0 false 0) (.split 1 (.split 5 (.split 7 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafHT 0 false 0)) (.leafHT 0 false 0))) (.split 9 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_0 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true), (7, false)]) 34
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true), (7, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true), (7, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, true), (7, false)]) 0 true ptree_0 = true := by decide
private def ptree_1 : SWARTree :=
  (.split 9 (.leafHT 0 false 0) (.split 8 (.split 6 (.split 7 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 1 (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 5 (.split 5 (.split 9 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 7 (.split 8 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 128))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_1 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, true), (1, false), (5, false), (7, false), (0, true), (2, true), (3, true)]) 31
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, true), (1, false), (5, false), (7, false), (0, true), (2, true), (3, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, true), (1, false), (5, false), (7, false), (0, true), (2, true), (3, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, true), (1, false), (5, false), (7, false), (0, true), (2, true), (3, true)]) 4 true ptree_1 = true := by decide
private def pcut_2 : SWARCut :=
  (.split 8 (.split 0 (.done (.leafHT 0 false 0)) (.split 1 (.split 2 (.done (.leafHT 0 false 0)) (.split 3 (.done (.pruneOrd 2 3)) (.split 4 (.done (.leafHT 0 false 0)) (.split 5 (.split 9 (.done (.leafHT 0 false 0)) (.split 7 (.split 0 (.done (.leafHT 0 false 0)) (.hole ptree_0)) (.done (.split 7 (.split 6 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 1 (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 5 (.split 5 (.split 9 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 6 (.split 8 (.leafHT 0 false 0) (.pruneOrd 8 6)) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0))))) (.done (.leafHT 0 false 0)))))) (.done (.leafHT 0 false 0)))) (.done (.pruneOrd 8 6)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_2 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false)]) 25
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false), (6, false)]) pcut_2 = true := by decide
private lemma ok_2 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false)]) 24
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true), (0, true), (3, true), (9, true), (2, true), (4, true), (0, true), (3, true), (4, true), (1, false), (8, true), (2, true), (5, false)]) 6 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ok_0⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, trivial⟩)
private def pcut_3 : SWARCut :=
  (.split 0 (.done (.leafHT 0 false 0)) (.split 3 (.done (.leafHT 0 false 0)) (.split 9 (.done (.split 1 (.leafHT 0 false 0) (.leafHT 0 false 32))) (.split 2 (.done (.leafHT 0 false 0)) (.split 4 (.done (.leafHT 0 false 0)) (.split 0 (.done (.leafHT 0 false 258)) (.split 3 (.done (.leafHT 0 false 258)) (.split 4 (.done (.leafHT 0 false 258)) (.split 1 (.split 8 (.done (.split 5 (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 128) (.leafHT 0 false 128)))))))) (.leafHT 0 false 0))) (.split 2 (.done (.leafHT 0 false 0)) (.split 5 (.split 6 (.hole pcut_2.toTree) (.split 1 (.split 5 (.split 7 (.split 0 (.done (.leafHT 0 false 0)) (.split 2 (.done (.leafHT 0 false 0)) (.split 3 (.done (.pruneOrd 2 3)) (.split 4 (.done (.leafHT 0 false 0)) (.hole ptree_1))))) (.done (.split 8 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 256)) (.leafHT 0 false 0)))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0)))) (.done (.leafHT 0 false 0))))) (.done (.split 5 (.leafHT 0 false 256) (.leafHT 0 false 0))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_3 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true), (7, true)]) pcut_3 = true := by decide
private lemma ok_3 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true)]) 11
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false), (4, true), (6, true)]) 7 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨ok_2, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private def pcut_4 : SWARCut :=
  (.split 4 (.done (.leafHT 0 false 0)) (.split 6 (.done (.split 8 (.split 5 (.leafHT 1 false 2) (.split 0 (.leafHT 0 false 0) (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 1 false 0) (.split 1 (.leafHT 0 false 0) (.leafHT 0 false 128))))))) (.pruneOrd 8 6))) (.split 7 (.done (.split 0 (.leafHT 0 false 0) (.split 3 (.leafHT 0 false 0) (.split 9 (.leafHT 1 false 0) (.split 2 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 1 (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 32) (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 1 (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 256) (.leafHT 0 false 256)))) (.leafHT 0 false 0)) (.leafHT 0 false 0))))))))))) (.leafHT 0 false 32)))))))) (.hole pcut_3.toTree))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_4 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false)]) 9
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false), (7, false)]) pcut_4 = true := by decide
private lemma ok_4 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false)]) 8
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false), (6, false)]) 7 false pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩)
private def ptree_5 : SWARTree :=
  (.split 7 (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 6 (.split 7 (.split 2 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 2) (.split 1 (.leafHT 0 false 288) (.leafHT 0 false 0))))) (.split 2 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 2) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 128)) (.leafHT 0 false 0))))) (.leafHT 0 false 0))))))) (.leafHT 0 false 0))))) (.leafHT 0 false 274))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_5 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false)]) 7
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false), (5, false), (3, true), (8, false)]) 6 true ptree_5 = true := by decide
private def ptree_6 : SWARTree :=
  (.split 0 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 5 (.split 6 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 1 (.split 5 (.split 9 (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 6 (.split 8 (.leafHT 0 false 128) (.pruneOrd 8 6)) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))))) (.leafLin 15)) (.leafHT 0 false 0)) (.leafHT 0 false 0))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_6 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, false)]) 33
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false), (8, false), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (9, false)]) 7 false ptree_6 = true := by decide
private def ptree_7 : SWARTree :=
  (.split 1 (.split 5 (.split 7 (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 9 (.split 8 (.split 6 (.split 7 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 1 (.split 2 (.leafLin 15) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.leafTan 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafLin 14)))))) (.leafHT 0 false 0)) (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 128))) (.leafLin 12)))))) (.split 8 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 256)) (.leafHT 0 false 0))) (.leafHT 0 false 0)) (.leafHT 0 false 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_7 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false)]) 24
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true), (0, true), (1, false), (2, true), (3, true), (4, true), (5, false)]) 6 true ptree_7 = true := by decide
private def pcut_8 : SWARCut :=
  (.split 0 (.done (.leafHT 0 false 0)) (.split 1 (.split 2 (.done (.leafHT 0 false 0)) (.split 3 (.done (.pruneOrd 2 3)) (.split 4 (.done (.leafHT 0 false 0)) (.split 5 (.split 6 (.split 8 (.split 0 (.done (.leafHT 0 false 0)) (.split 1 (.split 2 (.done (.leafHT 0 false 0)) (.split 3 (.done (.pruneOrd 2 3)) (.split 4 (.done (.leafHT 0 false 0)) (.split 5 (.split 9 (.split 7 (.hole ptree_6) (.done (.split 7 (.split 6 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 1 (.split 1 (.split 2 (.leafLin 15) (.leafTan 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0)))))) (.done (.leafHT 0 false 0)))) (.done (.pruneOrd 8 6))) (.hole ptree_7)) (.done (.leafHT 0 false 0)))))) (.done (.leafHT 0 false 0))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_8 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true)]) 18
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true), (8, true)]) pcut_8 = true := by decide
private lemma ok_8 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true)]) 17
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false), (6, true), (0, true), (2, true), (3, true), (4, true), (9, false), (7, true)]) 8 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_6, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, ok_7⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private def pcut_9 : SWARCut :=
  (.split 6 (.done (.split 8 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 2)) (.pruneOrd 8 6))) (.split 0 (.done (.leafHT 0 false 0)) (.split 2 (.done (.leafHT 0 false 0)) (.split 3 (.done (.pruneOrd 2 3)) (.split 4 (.done (.leafHT 0 false 0)) (.split 9 (.split 7 (.done (.split 0 (.leafHT 0 false 0) (.split 1 (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 32) (.split 0 (.leafHT 0 false 0) (.split 1 (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 7 (.leafHT 0 false 0) (.split 9 (.split 6 (.leafHT 0 false 256) (.leafHT 0 false 256)) (.leafHT 0 false 0))) (.leafHT 0 false 0))))) (.leafHT 0 false 0))))))) (.leafHT 0 false 0)))) (.split 8 (.done (.split 0 (.leafHT 0 false 0) (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.split 1 (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 8 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 128) (.leafHT 0 false 128))) (.leafHT 0 false 0))))))) (.leafHT 0 false 32)) (.leafHT 0 false 0)))))) (.hole pcut_8.toTree))) (.done (.leafHT 0 false 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_9 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false)]) 10
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false), (7, false)]) pcut_9 = true := by decide
private lemma ok_9 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false)]) 9
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, true), (3, true), (5, false), (4, true), (6, false), (8, false)]) 7 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_8⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private def pcut_10 : SWARCut :=
  (.split 5 (.split 3 (.done (.pruneOrd 2 3)) (.split 8 (.split 6 (.split 7 (.hole pcut_4.toTree) (.done (.split 0 (.leafHT 0 false 0) (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 7 (.split 6 (.split 4 (.leafHT 0 false 0) (.split 8 (.split 1 (.leafHT 0 false 0) (.leafHT 0 false 544)) (.pruneOrd 8 6))) (.split 2 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 2) (.split 0 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 1 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 64)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))))))) (.leafHT 0 false 0))))))) (.hole ptree_5)) (.done (.pruneOrd 8 9)))) (.done (.split 3 (.pruneOrd 2 3) (.split 8 (.split 6 (.split 7 (.split 0 (.leafHT 0 false 0) (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 5 (.split 7 (.split 6 (.leafHT 0 false 0) (.leafHT 0 false 514)) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 64) (.leafHT 0 false 2)))) (.leafHT 0 false 0))))) (.leafHT 0 false 10)) (.split 7 (.leafHT 0 false 515) (.leafHT 0 false 0))) (.pruneOrd 8 9)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_10 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true), (9, false)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true), (9, false)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true), (9, false)]) pcut_10 = true := by decide
private lemma ok_10 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true)]) 3
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true)]) 9 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨⟨trivial, ⟨⟨⟨ok_4, trivial⟩, ok_5⟩, trivial⟩⟩, trivial⟩)
private def pcut_11 : SWARCut :=
  (.split 9 (.hole pcut_10.toTree) (.split 3 (.done (.pruneOrd 2 3)) (.split 5 (.split 4 (.done (.split 8 (.split 7 (.split 6 (.leafHT 0 false 0) (.split 4 (.split 8 (.leafHT 0 false 34) (.pruneOrd 8 4)) (.split 0 (.split 2 (.leafHT 0 false 0) (.pruneOrd 2 0)) (.leafHT 0 false 0)))) (.leafHT 0 false 5)) (.pruneOrd 8 4))) (.split 6 (.split 8 (.split 7 (.hole pcut_9.toTree) (.done (.split 0 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 260) (.leafHT 1 true 256)))))) (.done (.pruneOrd 8 6))) (.done (.split 7 (.split 8 (.split 2 (.leafHT 0 false 0) (.split 0 (.pruneOrd 2 0) (.split 3 (.pruneOrd 2 3) (.split 4 (.leafHT 0 false 0) (.split 6 (.split 9 (.split 7 (.leafHT 0 false 256) (.leafHT 1 true 256)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 160)) (.leafHT 1 true 256))))) (.done (.split 6 (.split 8 (.split 7 (.leafHT 0 false 2) (.leafHT 0 false 0)) (.pruneOrd 8 6)) (.split 4 (.split 8 (.split 6 (.leafHT 0 false 0) (.split 2 (.pruneOrd 6 2) (.split 0 (.pruneOrd 2 0) (.leafHT 0 false 0)))) (.pruneOrd 8 4)) (.leafHT 1 true 256)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_11 :
    checkCutNonHoles allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false), (2, true)]) 3
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false), (2, true)])
      (walkML (initML H4899) [(0, true), (1, false), (2, true)])
      (walkML (initML T4899) [(0, true), (1, false), (2, true)]) pcut_11 = true := by decide
private lemma ok_11 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H4899 T4899) [(0, true), (1, false)])
      (walkML (initML H4899) [(0, true), (1, false)])
      (walkML (initML T4899) [(0, true), (1, false)]) 2 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨ok_10, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_9, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private def ptree_12 : SWARTree :=
  (.split 2 (.pruneOrd 1 2) (.split 3 (.pruneOrd 1 3) (.split 5 (.split 9 (.split 8 (.split 7 (.split 6 (.split 0 (.leafHT 0 false 0) (.split 1 (.split 3 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 6 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 544)) (.split 2 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 128) (.leafHT 0 false 32))))))) (.leafHT 0 false 0))) (.leafHT 0 false 32)) (.leafHT 1 true 32)) (.pruneOrd 8 9)) (.split 7 (.leafHT 1 true 112) (.leafHT 0 false 45))) (.split 0 (.leafHT 0 false 704) (.split 1 (.split 6 (.split 7 (.leafHT 1 true 64) (.leafHT 0 false 72)) (.leafHT 0 false 640)) (.leafHT 0 false 192))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_12 :
    checkChild allOrds_4899 faces_4899 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H4899 T4899) [(0, true)])
      (walkML (initML H4899) [(0, true)])
      (walkML (initML T4899) [(0, true)]) 1 true ptree_12 = true := by decide
private def pcut_13 : SWARCut :=
  (.split 0 (.done (.split 1 (.split 2 (.split 4 (.leafHT 1 false 232) (.pruneOrd 4 0)) (.pruneOrd 2 0)) (.pruneOrd 1 0))) (.split 1 (.split 2 (.done (.split 6 (.split 8 (.split 3 (.split 7 (.leafHT 1 false 32) (.pruneOrd 7 3)) (.split 7 (.split 5 (.leafHT 1 false 528) (.split 0 (.leafHT 0 false 528) (.split 1 (.leafHT 0 false 528) (.split 2 (.pruneOrd 1 2) (.leafHT 0 false 536))))) (.split 5 (.split 0 (.leafHT 0 false 88) (.split 7 (.leafHT 1 false 72) (.leafHT 0 false 94))) (.split 0 (.split 5 (.leafHT 0 false 136) (.pruneOrd 5 0)) (.split 1 (.leafHT 0 false 536) (.split 2 (.pruneOrd 1 2) (.split 7 (.split 9 (.split 4 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 8) (.leafHT 0 false 0))) (.leafHT 0 false 0)) (.leafHT 0 false 8)))))))) (.pruneOrd 8 6)) (.pruneOrd 6 2))) (.hole pcut_11.toTree)) (.hole ptree_12)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_13 :
    checkCutNonHoles allOrds_4899 faces_4899 rootBox 0 (mulMask 10 H4899 T4899) (initML H4899) (initML T4899) pcut_13 = true := by decide
private lemma ok_root :
    checkSWAR H4899 T4899 allOrds_4899 faces_4899 pcut_13.toTree = true :=
  checkSWAR_of_cut pcut_13 non_13 ⟨trivial, ⟨⟨trivial, ok_11⟩, ok_12⟩⟩

theorem t4899_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t4899) : False := by
  apply swar_sub_impossible (symOrds := symOrds_4899) (ord9Steps := ord9_4899)
    (faces := faces_4899) (tr := pcut_13.toTree) ht hr hn h11 hp
  · intro q
    rw [H4899_eq, T4899_eq]
    exact hdom_4899 q
  · exact hord9_4899
  · rw [H4899_eq, T4899_eq]
    exact hfaces_4899
  · rw [H4899_eq, T4899_eq, allOrds_4899_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4899
