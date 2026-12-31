import TenSWARSub
import TenF3Extra

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9472

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9472 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private def H9472 : ℕ := 0x8888888888888800000000000000000088008800800080000000000000000000888800008080000000000000000000008000000000000000000000000000000080808000800000000000000000000000800080008000000000000000000000008080000080000000000000000000000080000000000000000000000000000000
private def T9472 : ℕ := 0x30000000000000007000000000000000500000000000000070000000000000077000000000000007700000000000000000000000000000000000000000003010300000000000f0f0f000000000001050500000000000f0f0f0000000f0033557f0000000f007f7f7f

private lemma H9472_eq : assemble ten t9472.rows true = H9472 := by decide
private lemma T9472_eq : assemble ten t9472.rows false = T9472 := by decide

private def symOrds_9472 : List (Idx × Idx) := [(0, 1), (1, 6), (2, 9)]

private def ord9_9472 : List Ord9Step := [
  { u := 2, l := 6, fH := true, fT := false, P := (.merge 6 7 (.merge 2 8 (.wire 4 4 105 568 579) (.wire 0 0 0 0 0) (.wire 3 3 96 320 568) (.wire 65 68 7 568 568) (.wire 4 4 96 584 568)) (.wire 7 7 416 568 920) (.wire 7 137 274 420 568) (.merge 3 9 (.wire 8 8 7 292 370) (.wire 0 0 0 0 0) (.wire 7 276 560 577 354) (.wire 7 56 73 292 338) (.wire 8 8 3 3 276)) (.wire 4 4 353 568 579)) },
  { u := 3, l := 1, fH := true, fT := false, P := (.merge 1 4 (.merge 1 9 (.wire 2 2 73 73 420) (.wire 40 288 384 520 193) (.wire 8 8 64 64 517) (.wire 10 66 73 420 420) (.wire 8 8 34 386 420)) (.wire 73 73 560 420 916) (.wire 73 336 517 420 568) (.merge 1 9 (.wire 3 10 73 420 420) (.wire 40 288 384 520 193) (.wire 320 73 517 552 420) (.wire 36 40 260 73 322) (.wire 8 8 35 195 420)) (.wire 8 8 195 420 610)) },
  { u := 4, l := 0, fH := true, fT := false, P := (.merge 0 3 (.merge 0 9 (.wire 1 1 82 82 420) (.wire 48 160 384 528 322) (.wire 16 16 64 64 518) (.wire 17 65 82 420 420) (.wire 16 16 33 385 420)) (.wire 82 82 552 420 908) (.wire 82 200 518 420 568) (.merge 0 9 (.wire 3 17 82 420 420) (.wire 48 160 384 528 322) (.wire 192 82 518 560 420) (.wire 36 48 132 82 193) (.wire 16 16 35 323 420)) (.wire 16 16 323 420 609)) },
  { u := 5, l := 0, fH := true, fT := false, P := (.merge 0 2 (.merge 0 9 (.wire 3 137 168 304 338) (.wire 160 160 322 322 536) (.wire 2 2 32 32 200) (.wire 3 168 304 201 338) (.wire 32 32 27 323 408)) (.wire 164 388 536 552 338) (.wire 168 200 304 518 518) (.merge 0 7 (.wire 65 544 304 515 338) (.wire 160 160 322 322 536) (.wire 514 514 168 200 304) (.wire 40 288 520 322 515) (.wire 32 32 321 784 539)) (.wire 32 32 338 387 729)) },
  { u := 5, l := 1, fH := true, fT := false, P := (.merge 1 2 (.merge 1 9 (.wire 3 138 304 304 201) (.wire 160 288 384 536 536) (.wire 1 1 32 32 336) (.wire 3 168 304 201 338) (.wire 32 32 27 195 408)) (.wire 292 388 536 560 201) (.wire 168 168 336 336 517) (.merge 1 8 (.wire 66 544 168 515 201) (.wire 160 288 384 536 536) (.wire 513 513 168 168 336) (.wire 48 160 528 193 515) (.wire 32 32 194 648 539)) (.wire 32 32 201 387 858)) },
  { u := 5, l := 6, fH := true, fT := false, P := (.merge 3 6 (.merge 3 7 (.wire 9 280 304 548 519) (.wire 48 48 388 388 515) (.wire 1 1 32 32 274) (.wire 9 304 548 282 519) (.wire 32 32 269 519 792)) (.merge 4 6 (.wire 18 160 145 548 519) (.wire 160 288 384 515 515) (.wire 32 32 578 644 453) (.wire 48 48 388 388 515) (.wire 129 129 274 274 548)) (.wire 32 32 519 593 470) (.wire 56 388 416 536 519) (.wire 137 137 274 274 548)) },
  { u := 7, l := 1, fH := true, fT := false, P := (.merge 1 2 (.merge 1 8 (.wire 2 2 193 193 568) (.wire 40 288 384 520 193) (.wire 1 1 128 128 336) (.wire 3 130 193 568 568) (.wire 128 128 34 522 568)) (.wire 73 193 292 388 568) (.wire 193 336 517 420 568) (.merge 1 8 (.wire 66 130 193 568 568) (.wire 40 288 384 520 193) (.wire 513 193 336 416 568) (.wire 48 160 528 193 515) (.wire 128 128 98 75 568)) (.wire 128 128 75 291 568)) },
  { u := 8, l := 0, fH := true, fT := false, P := (.merge 0 2 (.merge 0 7 (.wire 1 1 322 322 568) (.wire 48 160 384 528 322) (.wire 2 2 256 256 200) (.wire 3 257 322 568 568) (.wire 256 256 33 529 568)) (.wire 82 164 322 388 568) (.wire 200 322 518 420 568) (.merge 0 7 (.wire 65 257 322 568 568) (.wire 48 160 384 528 322) (.wire 514 200 322 416 568) (.wire 40 288 520 322 515) (.wire 256 256 97 83 568)) (.wire 256 256 83 163 568)) },
  { u := 9, l := 6, fH := true, fT := false, P := (.merge 3 6 (.merge 3 4 (.wire 8 8 515 515 420) (.wire 36 48 132 528 515) (.wire 1 1 512 512 274) (.wire 9 520 515 420 420) (.wire 512 512 40 140 420)) (.merge 2 7 (.wire 4 4 515 560 370) (.wire 193 416 515 560 338) (.wire 128 128 3 3 560) (.wire 0 0 0 0 0) (.wire 69 292 515 784 114)) (.wire 512 512 71 113 420) (.wire 7 56 515 536 420) (.wire 137 274 515 420 568)) }
]

private def allOrds_9472 : List (Idx × Idx) := [(0, 1), (1, 6), (2, 9), (2, 6), (3, 1), (4, 0), (5, 0), (5, 1), (5, 6), (7, 1), (8, 0), (9, 6)]

private lemma allOrds_9472_eq :
    symOrds_9472 ++ ord9_9472.map (fun s => (s.u, s.l)) = allOrds_9472 := rfl

private def faces_9472 : List K3K2Face := [
  { bnd := [(1, true), (2, false), (3, false), (6, true), (7, true)], p1 := 4, p2 := 5, p3 := 8, q := 0, dual := true },
  { bnd := [(1, true), (2, false), (3, false), (6, true), (9, true)], p1 := 4, p2 := 5, p3 := 8, q := 0, dual := true }
]

private def σ01 : Fin 10 → Fin 10 := ![1, 0, 2, 4, 3, 5, 6, 8, 7, 9]
private def σ16 : Fin 10 → Fin 10 := ![0, 6, 7, 9, 4, 5, 1, 2, 8, 3]
private def σ29 : Fin 10 → Fin 10 := ![0, 1, 9, 7, 8, 5, 6, 3, 4, 2]
private lemma hdom_9472 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9472) = Bundles.avg q (Bundles.ind ∘ read H9472) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9472) = Bundles.avg q (Bundles.ind ∘ read T9472) ∧
      ∀ s ∈ symOrds_9472, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9472 T9472 σ01 = true := by decide
  have h2 : checkSymPerm H9472 T9472 σ16 = true := by decide
  have h3 : checkSymPerm H9472 T9472 σ29 = true := by decide
  obtain ⟨q1, hH1, hT1, h01, h16, _, _⟩ := sym_s3_sort (a := 0) (b := 1) (c := 6)
    h1 h2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q
  obtain ⟨q2, hH2, hT2, h2a, h2b, h2fix⟩ := sym_pair_le (a := 2) (b := 9) h3 (by decide) (by decide) q1
  have h01' : (q2 0 : ℝ) ≤ q2 1 := by
    rw [h2fix 0 (by decide), h2fix 1 (by decide)]; exact h01
  have h16' : (q2 1 : ℝ) ≤ q2 6 := by
    rw [h2fix 1 (by decide), h2fix 6 (by decide)]; exact h16
  have h29' : (q2 2 : ℝ) ≤ q2 9 := by rw [h2a, h2b]; exact min_le_max
  refine ⟨q2, hH2.trans hH1, hT2.trans hT1, fun s hs => ?_⟩
  simp only [symOrds_9472, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact h01'
  · exact h16'
  · exact h29'

private lemma hord9_9472 : ord9_9472.all (checkOrd9 t9472) = true := by decide

private lemma hfaces_9472 : faces_9472.all (checkFaceSub H9472 T9472) = true := by decide

private def ptree_0 : SWARTree :=
  (.split 0 (.leafHT 1 false 652) (.split 1 (.leafHT 0 false 652) (.split 6 (.pruneOrd 1 6) (.split 1 (.leafHT 0 false 668) (.split 6 (.pruneOrd 1 6) (.split 2 (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 3 (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 256) (.split 8 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 256) (.leafHT 0 false 256))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0))))))) (.leafHT 0 false 0)))) (.split 7 (.split 3 (.leafHT 0 false 0) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0))) (.leafHT 0 false 0))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_0 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, false)]) 8
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, false)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, false)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, false)]) 5 true ptree_0 = true := by decide
private def ptree_1 : SWARTree :=
  (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.split 0 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 5 (.leafHT 0 false 256) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafHT 0 false 0)) (.leafHT 0 false 0))) (.split 5 (.split 8 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_1 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true), (8, false), (2, false), (2, false), (2, false), (3, false), (3, false), (3, false), (7, true), (7, true), (7, true), (9, true), (0, true), (1, true), (2, false), (3, false), (4, true), (5, true), (8, true), (6, true), (7, true), (9, true), (1, true), (2, false)]) 40
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true), (8, false), (2, false), (2, false), (2, false), (3, false), (3, false), (3, false), (7, true), (7, true), (7, true), (9, true), (0, true), (1, true), (2, false), (3, false), (4, true), (5, true), (8, true), (6, true), (7, true), (9, true), (1, true), (2, false)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true), (8, false), (2, false), (2, false), (2, false), (3, false), (3, false), (3, false), (7, true), (7, true), (7, true), (9, true), (0, true), (1, true), (2, false), (3, false), (4, true), (5, true), (8, true), (6, true), (7, true), (9, true), (1, true), (2, false)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true), (8, false), (2, false), (2, false), (2, false), (3, false), (3, false), (3, false), (7, true), (7, true), (7, true), (9, true), (0, true), (1, true), (2, false), (3, false), (4, true), (5, true), (8, true), (6, true), (7, true), (9, true), (1, true), (2, false)]) 3 false ptree_1 = true := by decide
private def ptree_2 : SWARTree :=
  (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 21) (.split 7 (.leafLin 19) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 18) (.split 8 (.split 4 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.split 9 (.leafLin 16) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.split 9 (.leafLin 15) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.split 5 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_2 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true)]) 17
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false), (5, false), (0, true)]) 8 true ptree_2 = true := by decide
private def ptree_3 : SWARTree :=
  (.split 0 (.pruneOrd 5 0) (.split 8 (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 22) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 18) (.split 5 (.split 4 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.split 9 (.leafLin 16) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.leafTan 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0))) (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 21) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 17) (.split 4 (.leafHT 0 false 0) (.leafHT 0 false 16)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_3 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false)]) 15
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, false)]) 5 true ptree_3 = true := by decide
private def ptree_4 : SWARTree :=
  (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 21) (.split 7 (.leafLin 19) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 18) (.split 4 (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.leafHT 0 false 0) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.split 9 (.leafLin 16) (.split 1 (.leafLin 16) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafLin 16) (.split 9 (.leafLin 15) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 16) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 5 (.split 8 (.leafHT 0 false 0) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]))))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_4 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true), (0, true), (5, false)]) 17
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true), (0, true), (5, false)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true), (0, true), (5, false)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true), (0, true), (5, false)]) 8 false ptree_4 = true := by decide
private def pcut_5 : SWARCut :=
  (.split 0 (.done (.pruneOrd 4 0)) (.split 5 (.split 8 (.hole ptree_4) (.done (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 21) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 17) (.split 5 (.leafHT 0 false 0) (.leafHT 0 false 32)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0))))) (.done (.split 8 (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.leafLin 21) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafLin 17) (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 256)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0))) (.leafHT 0 false 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_5 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true)]) 15
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true), (4, true)]) pcut_5 = true := by decide
private lemma ok_5 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true)]) 14
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true), (4, true), (8, true), (1, true), (1, true), (6, true), (6, true)]) 4 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨⟨ok_4, trivial⟩, trivial⟩⟩)
private def pcut_6 : SWARCut :=
  (.split 4 (.done (.split 8 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 776) (.leafHT 0 false 776)))) (.split 8 (.done (.split 5 (.leafHT 0 false 148) (.leafHT 0 false 148))) (.split 1 (.done (.leafHT 0 false 0)) (.split 1 (.done (.leafHT 0 false 0)) (.split 6 (.done (.pruneOrd 1 6)) (.split 6 (.done (.pruneOrd 1 6)) (.split 4 (.split 5 (.split 0 (.done (.leafHT 0 false 0)) (.split 8 (.split 2 (.split 2 (.split 2 (.split 3 (.split 3 (.split 3 (.split 7 (.done (.leafLin 22)) (.split 7 (.done (.leafLin 20)) (.split 7 (.done (.leafHT 0 false 0)) (.split 9 (.done (.leafLin 19)) (.split 0 (.done (.leafHT 0 false 0)) (.split 1 (.done (.leafHT 0 false 0)) (.split 2 (.split 3 (.split 4 (.done (.leafHT 0 false 0)) (.split 5 (.done (.leafHT 0 false 0)) (.split 8 (.done (.leafHT 0 false 0)) (.split 6 (.done (.pruneOrd 1 6)) (.split 7 (.done (.leafLin 16)) (.split 9 (.done (.leafLin 16)) (.split 1 (.done (.leafHT 0 false 0)) (.split 2 (.split 3 (.hole ptree_1) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0)))))))))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0))))))))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0))) (.done (.leafHT 0 false 0))) (.done (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 0)))) (.hole ptree_2))) (.hole ptree_3)) (.hole pcut_5.toTree))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_6 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true)]) 8
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true), (5, true)]) pcut_6 = true := by decide
private lemma ok_6 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true)]) 7
      (walkP (mulMask 10 H9472 T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true)])
      (walkML (initML H9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true)])
      (walkML (initML T9472) [(0, false), (4, false), (8, false), (5, false), (0, true), (1, true), (6, true)]) 5 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_1, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_2⟩⟩, ok_3⟩, ok_5⟩⟩⟩⟩⟩⟩⟩)
private def ptree_7 : SWARTree :=
  (.split 7 (.split 4 (.split 8 (.split 5 (.leafHT 0 false 0) (.split 2 (.leafHT 1 false 24) (.split 9 (.pruneOrd 2 9) (.leafHT 0 false 24)))) (.leafHT 0 false 44)) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 8 (.leafHT 0 false 44) (.leafHT 0 false 0))))) (.split 8 (.split 4 (.leafHT 0 false 52) (.split 5 (.split 2 (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 0)))) (.split 9 (.pruneOrd 2 9) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 0)))))) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 4)))))) (.leafHT 0 false 135)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_7 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, false)]) 3 false ptree_7 = true := by decide
private def ptree_8 : SWARTree :=
  (.split 1 (.leafHT 0 false 0) (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 8 (.split 0 (.split 1 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 2 (.split 3 (.split 3 (.split 4 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 6 (.pruneOrd 1 6) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.leafTan 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0])))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))) (.leafHT 0 false 0)) (.split 8 (.split 4 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 0) (.split 0 (.split 1 (.leafLin 15) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 2 (.split 2 (.split 3 (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.leafLin 15)) (.leafHT 0 false 0)) (.leafLin 15)) (.leafLin 14)))) (.leafLin 14)))) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_8 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true), (4, false), (2, false), (5, false)]) 27
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true), (4, false), (2, false), (5, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true), (4, false), (2, false), (5, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true), (4, false), (2, false), (5, false)]) 0 false ptree_8 = true := by decide
private def ptree_9 : SWARTree :=
  (.split 2 (.split 3 (.split 5 (.split 0 (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 8 (.split 4 (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.split 1 (.leafLin 15) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 2 (.split 2 (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafLin 15)))) (.leafLin 14)))) (.leafHT 0 false 0)) (.split 5 (.leafHT 0 false 0) (.leafHT 0 false 32))))))) (.leafLin 13)) (.split 8 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 256)) (.leafHT 0 false 0))) (.leafHT 0 false 0)) (.leafHT 0 false 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_9 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true)]) 24
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false), (8, true), (1, true), (2, false), (6, true), (7, true), (9, true)]) 4 true ptree_9 = true := by decide
private def pcut_10 : SWARCut :=
  (.split 8 (.done (.split 0 (.split 1 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 32) (.leafHT 0 false 32))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)))) (.leafHT 0 false 0))) (.split 1 (.done (.leafHT 0 false 0)) (.split 2 (.split 6 (.done (.pruneOrd 1 6)) (.split 7 (.done (.leafHT 0 false 0)) (.split 9 (.done (.leafHT 0 false 0)) (.split 4 (.split 2 (.split 5 (.split 0 (.hole ptree_8) (.done (.leafHT 0 false 0))) (.done (.split 0 (.split 1 (.leafHT 0 false 0) (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 8 (.split 5 (.split 4 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 0 (.split 1 (.leafLin 15) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 2 (.split 2 (.split 3 (.leafTan 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (.leafLin 14)) (.leafHT 0 false 0)) (.leafLin 15)) (.leafLin 14)))) (.leafLin 14)))) (.leafHT 0 false 0)) (.split 4 (.leafHT 0 false 0) (.leafHT 0 false 16)))))) (.leafHT 0 false 0))) (.leafLin 13)))) (.done (.leafHT 0 false 0))) (.hole ptree_9))))) (.done (.leafHT 0 false 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_10 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false)]) 18
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true), (3, false)]) pcut_10 = true := by decide
private lemma ok_10 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true)]) 17
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false), (4, true), (0, false), (1, true), (6, true), (7, true), (9, true), (5, true)]) 3 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_8, trivial⟩, trivial⟩, trivial⟩, ok_9⟩⟩⟩⟩, trivial⟩⟩⟩)
private def ptree_11 : SWARTree :=
  (.split 0 (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 264) (.split 8 (.leafHT 0 false 0) (.split 0 (.split 1 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 2 (.split 2 (.split 3 (.split 4 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 256) (.leafHT 0 false 256))))))))) (.leafHT 0 false 0)) (.leafHT 0 false 0)) (.leafHT 0 false 0)))) (.leafHT 0 false 0)))))))) (.leafHT 0 false 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_11 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false)]) 10
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false), (5, false), (8, false)]) 4 false ptree_11 = true := by decide
private def pcut_12 : SWARCut :=
  (.split 5 (.split 8 (.split 4 (.hole ptree_11) (.split 0 (.split 1 (.done (.leafHT 0 false 0)) (.split 6 (.done (.pruneOrd 1 6)) (.split 7 (.done (.leafHT 0 false 0)) (.split 9 (.done (.leafHT 0 false 0)) (.split 5 (.done (.split 1 (.leafHT 0 false 0) (.split 3 (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 4) (.split 0 (.split 1 (.leafHT 0 false 0) (.split 2 (.split 5 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 4 (.leafHT 0 false 256) (.leafHT 0 false 256)))))) (.leafHT 0 false 0))) (.leafHT 0 false 0)))))) (.leafHT 0 false 0)))) (.split 3 (.hole pcut_10.toTree) (.done (.leafHT 0 false 0)))))))) (.done (.leafHT 0 false 0)))) (.done (.split 2 (.split 6 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 25) (.leafHT 1 true 24)))) (.leafHT 0 false 0)))) (.done (.split 8 (.split 1 (.leafHT 0 false 0) (.split 2 (.split 3 (.split 6 (.pruneOrd 1 6) (.split 4 (.leafHT 0 false 256) (.leafHT 1 true 256))) (.leafHT 0 false 0)) (.leafHT 0 false 0))) (.leafHT 0 false 24))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_12 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false)]) 8
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true), (4, false)]) pcut_12 = true := by decide
private lemma ok_12 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true)]) 7
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false), (7, true)]) 4 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨⟨⟨ok_11, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_10, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private def pcut_13 : SWARCut :=
  (.split 7 (.done (.split 4 (.split 8 (.leafHT 0 false 155) (.split 5 (.split 3 (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.leafHT 0 false 0))) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.leafHT 0 false 0)))) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.leafHT 0 false 8))))) (.leafHT 0 false 58))) (.split 4 (.hole pcut_12.toTree) (.done (.split 5 (.split 8 (.split 1 (.leafHT 0 false 0) (.split 3 (.split 6 (.pruneOrd 1 6) (.split 0 (.split 4 (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 5 (.leafHT 0 false 256) (.leafHT 1 true 256)))) (.pruneOrd 4 0)) (.leafHT 0 false 0))) (.leafHT 0 false 0))) (.leafHT 0 false 242)) (.leafHT 1 true 256)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_13 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false)]) 6
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true), (3, false)]) pcut_13 = true := by decide
private lemma ok_13 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false), (9, true)]) 3 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨ok_12, trivial⟩⟩)
private def pcut_14 : SWARCut :=
  (.split 9 (.split 3 (.hole ptree_7) (.done (.split 4 (.split 8 (.split 1 (.leafHT 0 false 0) (.split 6 (.pruneOrd 1 6) (.split 7 (.leafHT 0 false 20) (.leafHT 0 false 0)))) (.split 5 (.split 7 (.split 2 (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 0)))) (.split 9 (.pruneOrd 2 9) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 0)))))) (.leafHT 0 false 192)) (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 4)))))) (.split 6 (.leafHT 0 false 396) (.leafHT 0 false 384))))) (.split 3 (.hole pcut_13.toTree) (.done (.split 8 (.split 4 (.leafHT 0 false 57) (.leafHT 0 false 17)) (.split 5 (.split 7 (.split 0 (.leafHT 0 false 0) (.split 1 (.pruneOrd 0 1) (.split 6 (.pruneOrd 1 6) (.leafHT 0 false 0)))) (.leafHT 0 false 233)) (.leafHT 1 true 128))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_14 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true), (2, false)]) 4
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true), (2, false)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true), (2, false)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true), (2, false)]) pcut_14 = true := by decide
private lemma ok_14 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox [(0, true), (1, true), (6, true)]) 3
      (walkP (mulMask 10 H9472 T9472) [(0, true), (1, true), (6, true)])
      (walkML (initML H9472) [(0, true), (1, true), (6, true)])
      (walkML (initML T9472) [(0, true), (1, true), (6, true)]) 2 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨ok_7, trivial⟩, ⟨ok_13, trivial⟩⟩)
private def pcut_15 : SWARCut :=
  (.split 4 (.split 8 (.split 5 (.split 0 (.done (.leafHT 0 false 668)) (.split 1 (.done (.leafHT 0 false 136)) (.split 6 (.done (.pruneOrd 1 6)) (.split 5 (.split 5 (.done (.split 0 (.leafHT 1 false 652) (.split 1 (.leafHT 0 false 652) (.split 6 (.pruneOrd 1 6) (.split 1 (.split 6 (.leafHT 0 false 652) (.split 2 (.leafHT 0 false 520) (.split 7 (.split 3 (.leafHT 0 false 0) (.leafHT 0 false 512)) (.leafHT 0 false 0)))) (.split 6 (.pruneOrd 1 6) (.split 2 (.split 7 (.leafHT 0 false 0) (.split 9 (.leafHT 0 false 0) (.split 3 (.leafHT 1 false 12) (.leafHT 0 false 8)))) (.split 9 (.pruneOrd 2 9) (.split 3 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 4)) (.leafHT 0 false 8)))))))))) (.hole ptree_0)) (.hole pcut_6.toTree))))) (.done (.pruneOrd 5 0))) (.done (.pruneOrd 8 0))) (.done (.pruneOrd 4 0)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_15 :
    checkCutNonHoles allOrds_9472 faces_9472 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9472 T9472) [(0, false)])
      (walkML (initML H9472) [(0, false)])
      (walkML (initML T9472) [(0, false)]) pcut_15 = true := by decide
private lemma ok_15 :
    checkChild allOrds_9472 faces_9472 (walkB rootBox []) 0
      (walkP (mulMask 10 H9472 T9472) [])
      (walkML (initML H9472) [])
      (walkML (initML T9472) []) 0 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_0⟩, ok_6⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private def pcut_16 : SWARCut :=
  (.split 0 (.hole pcut_15.toTree) (.split 1 (.done (.pruneOrd 0 1)) (.split 6 (.done (.pruneOrd 1 6)) (.split 2 (.hole pcut_14.toTree) (.done (.split 9 (.pruneOrd 2 9) (.split 3 (.split 4 (.split 0 (.split 5 (.split 8 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 4)) (.leafHT 0 false 2)) (.leafHT 0 false 384)) (.split 1 (.pruneOrd 0 1) (.leafHT 0 false 416))) (.split 7 (.leafHT 0 false 281) (.leafHT 1 true 32))) (.split 8 (.split 4 (.leafHT 0 false 153) (.leafHT 0 false 131)) (.leafHT 1 true 32)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_16 :
    checkCutNonHoles allOrds_9472 faces_9472 rootBox 0 (mulMask 10 H9472 T9472) (initML H9472) (initML T9472) pcut_16 = true := by decide
private lemma ok_root :
    checkSWAR H9472 T9472 allOrds_9472 faces_9472 pcut_16.toTree = true :=
  checkSWAR_of_cut pcut_16 non_16 ⟨ok_15, ⟨trivial, ⟨trivial, ⟨ok_14, trivial⟩⟩⟩⟩

theorem t9472_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9472) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9472) (ord9Steps := ord9_9472)
    (faces := faces_9472) (tr := pcut_16.toTree) ht hr hn h11 hp
  · intro q
    rw [H9472_eq, T9472_eq]
    exact hdom_9472 q
  · exact hord9_9472
  · rw [H9472_eq, T9472_eq]
    exact hfaces_9472
  · rw [H9472_eq, T9472_eq, allOrds_9472_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9472
