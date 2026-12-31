import TenSWARSub
import TenF3Extra

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4509

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t4509 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private def H4509 : ℕ := 0x8800880080008000880000008000000080008000000000000000000000000000800080000000000000000000000000000000000000000000000000000000000080000000000000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000
private def T4509 : ℕ := 0x3000300000000000300070003000300330033000300070033007700030003003300330007000700770077003300330033003300770077007700770000000001030103000000000103050f000301031133113300030f0f33337f7f0003010311331133000f050f557f557f0033113311331133007f7f7f7f7f7f7f

private lemma H4509_eq : assemble ten t4509.rows true = H4509 := by decide
private lemma T4509_eq : assemble ten t4509.rows false = T4509 := by decide

private def symOrds_4509 : List (Idx × Idx) := [(1, 3)]

private def ord9_4509 : List Ord9Step := [
  { u := 2, l := 0, fH := true, fT := false, P := (.merge 3 9 (.wire 8 8 338 420 167) (.wire 0 0 0 0 0) (.merge 0 7 (.wire 1 1 560 338 870) (.wire 512 512 164 164 338) (.wire 6 6 192 192 560) (.wire 65 65 292 560 786) (.wire 513 37 548 338 338)) (.wire 7 56 201 338 420) (.wire 8 8 338 420 167)) },
  { u := 2, l := 4, fH := true, fT := false, P := (.merge 3 9 (.wire 8 8 71 420 498) (.wire 0 0 0 0 0) (.merge 2 8 (.wire 7 193 560 560 198) (.wire 512 512 65 65 416) (.wire 3 193 416 560 850) (.wire 65 66 129 164 560) (.wire 164 193 530 560 71)) (.wire 7 56 201 338 420) (.wire 8 8 3 3 420)) },
  { u := 5, l := 0, fH := true, fT := false, P := (.merge 0 9 (.merge 1 6 (.wire 2 2 9 9 420) (.wire 0 0 0 0 0) (.wire 1 1 336 120 420) (.wire 3 9 56 274 416) (.wire 2 2 9 9 420)) (.wire 520 520 164 164 338) (.wire 200 518 338 420 568) (.wire 7 56 201 338 420) (.wire 8 8 338 420 167)) },
  { u := 6, l := 0, fH := true, fT := false, P := (.merge 0 7 (.wire 9 66 66 293 568) (.wire 66 66 420 568 908) (.wire 66 72 518 420 568) (.wire 66 7 73 292 568) (.wire 66 66 292 568 781)) },
  { u := 6, l := 7, fH := false, fT := true, P := (.merge 0 6 (.merge 4 9 (.wire 9 24 19 420 420) (.wire 9 520 515 420 420) (.wire 9 386 552 420 519) (.wire 9 7 56 402 420) (.wire 8 8 3 3 420)) (.wire 0 0 0 0 0) (.merge 3 6 (.wire 8 8 518 420 914) (.wire 0 0 0 0 0) (.wire 192 518 560 338 420) (.wire 136 274 518 420 568) (.wire 8 8 518 418 420)) (.wire 137 274 420 519 568) (.merge 1 9 (.wire 3 9 10 420 420) (.wire 0 0 0 0 0) (.wire 9 388 416 517 568) (.wire 9 9 38 402 420) (.wire 8 8 3 3 420))) },
  { u := 7, l := 0, fH := true, fT := false, P := (.merge 1 6 (.wire 2 2 420 568 397) (.wire 0 0 0 0 0) (.merge 0 2 (.wire 1 1 336 568 1000) (.wire 64 64 164 164 792) (.wire 136 136 516 516 336) (.wire 513 513 336 416 120) (.wire 65 336 385 568 680)) (.wire 137 274 420 519 568) (.wire 2 2 420 568 397)) },
  { u := 7, l := 4, fH := true, fT := false, P := (.merge 1 6 (.wire 2 2 420 649 828) (.wire 0 0 0 0 0) (.merge 2 5 (.wire 5 336 336 649 652) (.wire 513 513 336 416 120) (.wire 1 1 336 336 680) (.wire 5 5 520 520 336) (.wire 88 336 388 517 649)) (.wire 137 274 420 519 568) (.wire 2 2 9 9 420)) },
  { u := 8, l := 0, fH := true, fT := false, P := (.merge 0 6 (.merge 1 9 (.wire 3 9 10 420 420) (.wire 0 0 0 0 0) (.wire 1 1 420 568 792) (.wire 3 9 56 274 292) (.wire 8 8 3 3 420)) (.wire 66 66 164 388 568) (.wire 200 518 338 420 568) (.wire 137 274 420 519 568) (.wire 2 2 420 568 397)) },
  { u := 9, l := 0, fH := true, fT := false, P := (.merge 0 2 (.wire 3 520 520 338 417) (.wire 520 520 338 420 230) (.wire 514 520 200 338 420) (.wire 520 137 416 515 338) (.wire 520 520 416 338 227)) },
  { u := 9, l := 2, fH := false, fT := true, P := (.merge 0 9 (.merge 4 6 (.wire 3 18 25 420 420) (.wire 3 66 73 420 420) (.wire 3 44 322 201 420) (.wire 3 137 274 60 420) (.wire 2 2 9 9 420)) (.wire 0 0 0 0 0) (.merge 1 9 (.wire 2 2 200 420 124) (.wire 0 0 0 0 0) (.wire 516 200 336 420 568) (.wire 6 56 200 338 420) (.wire 2 2 200 300 420)) (.wire 7 56 201 338 420) (.merge 3 6 (.wire 3 9 10 420 420) (.wire 0 0 0 0 0) (.wire 3 164 193 292 338) (.wire 3 3 392 60 420) (.wire 2 2 9 9 420))) }
]

private def allOrds_4509 : List (Idx × Idx) := [(1, 3), (2, 0), (2, 4), (5, 0), (6, 0), (6, 7), (7, 0), (7, 4), (8, 0), (9, 0), (9, 2)]

private lemma allOrds_4509_eq :
    symOrds_4509 ++ ord9_4509.map (fun s => (s.u, s.l)) = allOrds_4509 := rfl

private def faces_4509 : List K3K2Face := [
  
]

private def σ13 : Fin 10 → Fin 10 := ![0, 3, 7, 1, 4, 8, 9, 2, 5, 6]
private lemma hdom_4509 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H4509) = Bundles.avg q (Bundles.ind ∘ read H4509) ∧
      Bundles.avg q' (Bundles.ind ∘ read T4509) = Bundles.avg q (Bundles.ind ∘ read T4509) ∧
      ∀ s ∈ symOrds_4509, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H4509 T4509 σ13 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 3) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_4509, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_4509 : ord9_4509.all (checkOrd9 t4509) = true := by decide

private lemma hfaces_4509 : faces_4509.all (checkFaceSub H4509 T4509) = true := by decide

private def ptree_0 : SWARTree :=
  (.split 4 (.split 2 (.split 7 (.leafHT 0 false 0) (.pruneOrd 7 4)) (.pruneOrd 2 4)) (.split 4 (.split 6 (.leafHT 0 false 420) (.split 7 (.pruneOrd 6 7) (.split 7 (.leafHT 2 false 36) (.pruneOrd 7 4)))) (.split 4 (.split 6 (.split 8 (.leafHT 0 false 0) (.leafHT 0 false 164)) (.split 7 (.pruneOrd 6 7) (.split 7 (.leafHT 2 false 36) (.split 7 (.split 2 (.leafHT 0 false 288) (.leafHT 0 false 288)) (.pruneOrd 7 0))))) (.split 2 (.split 9 (.leafHT 0 false 256) (.pruneOrd 9 2)) (.split 2 (.leafHT 2 false 160) (.split 2 (.split 5 (.leafHT 0 false 384) (.leafHT 0 false 384)) (.pruneOrd 2 0)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_0 :
    checkChild allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 8
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 0 false ptree_0 = true := by decide
private def pcut_1 : SWARCut :=
  (.split 3 (.done (.pruneOrd 1 3)) (.split 0 (.hole ptree_0) (.done (.split 2 (.split 9 (.leafHT 0 false 368) (.pruneOrd 9 2)) (.split 4 (.pruneOrd 2 4) (.split 2 (.split 5 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 256)) (.split 6 (.leafHT 0 false 256) (.split 7 (.pruneOrd 6 7) (.leafHT 0 false 256)))) (.split 4 (.pruneOrd 2 4) (.split 2 (.split 5 (.split 7 (.leafHT 0 false 0) (.leafHT 0 false 256)) (.split 6 (.leafHT 0 false 128) (.split 7 (.pruneOrd 6 7) (.leafHT 0 false 256)))) (.split 4 (.pruneOrd 2 4) (.split 5 (.split 7 (.leafHT 0 false 288) (.split 8 (.leafHT 0 false 32) (.leafHT 0 false 128))) (.split 6 (.leafHT 0 false 128) (.split 7 (.pruneOrd 6 7) (.leafHT 0 false 288)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_1 :
    checkCutNonHoles allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)]) 7
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML H4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)])
      (walkML (initML T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true)]) pcut_1 = true := by decide
private lemma ok_1 :
    checkChild allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 6
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML H4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)])
      (walkML (initML T4509) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true)]) 1 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨ok_0, trivial⟩⟩)
private def ptree_2 : SWARTree :=
  (.split 6 (.split 7 (.split 8 (.leafHT 0 false 36) (.split 9 (.split 2 (.leafHT 0 false 48) (.split 5 (.leafHT 0 false 96) (.leafHT 0 false 64))) (.leafHT 0 false 44))) (.split 4 (.pruneOrd 7 4) (.split 1 (.leafHT 0 false 804) (.split 8 (.leafHT 0 false 165) (.split 5 (.split 2 (.leafHT 0 false 4) (.split 9 (.leafHT 0 false 32) (.leafHT 0 false 140))) (.leafHT 0 false 160)))))) (.split 7 (.pruneOrd 6 7) (.split 4 (.pruneOrd 7 4) (.split 5 (.split 2 (.leafHT 0 false 260) (.split 8 (.leafHT 0 false 33) (.leafHT 0 false 132))) (.split 2 (.split 9 (.leafHT 0 false 256) (.pruneOrd 9 2)) (.leafHT 0 false 293))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_2 :
    checkChild allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, false)])
      (walkML (initML H4509) [(0, true), (1, false)])
      (walkML (initML T4509) [(0, true), (1, false)]) 3 true ptree_2 = true := by decide
private def ptree_3 : SWARTree :=
  (.split 4 (.pruneOrd 2 4) (.split 5 (.split 9 (.split 6 (.split 7 (.leafHT 0 false 96) (.split 8 (.leafHT 0 false 96) (.leafHT 0 false 32))) (.leafHT 0 false 395)) (.split 8 (.leafHT 0 false 169) (.split 7 (.leafHT 0 false 40) (.leafHT 1 true 1)))) (.split 9 (.split 2 (.split 6 (.split 8 (.leafHT 0 false 64) (.split 7 (.leafHT 0 false 192) (.leafHT 0 false 0))) (.split 7 (.pruneOrd 6 7) (.leafHT 0 false 3))) (.split 0 (.pruneOrd 2 0) (.split 4 (.pruneOrd 2 4) (.split 1 (.split 7 (.split 6 (.leafHT 0 false 64) (.pruneOrd 6 7)) (.leafHT 0 false 40)) (.leafHT 1 true 448))))) (.split 8 (.split 7 (.leafHT 0 false 128) (.leafHT 0 false 36)) (.leafHT 1 true 192)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma ok_3 :
    checkChild allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, true), (3, true)])
      (walkML (initML H4509) [(0, true), (1, true), (3, true)])
      (walkML (initML T4509) [(0, true), (1, true), (3, true)]) 2 true ptree_3 = true := by decide
private def pcut_4 : SWARCut :=
  (.split 3 (.done (.pruneOrd 1 3)) (.split 2 (.done (.split 9 (.split 4 (.split 7 (.split 6 (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 2 (.split 9 (.leafHT 1 false 0) (.pruneOrd 9 2)) (.split 4 (.pruneOrd 2 4) (.split 0 (.leafHT 0 false 0) (.split 1 (.leafHT 0 false 0) (.split 3 (.pruneOrd 1 3) (.split 9 (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 128) (.leafHT 0 false 128)))) (.split 5 (.leafHT 0 false 0) (.split 8 (.leafHT 0 false 0) (.split 6 (.leafHT 0 false 128) (.leafHT 0 false 128)))))))))))) (.pruneOrd 6 7)) (.pruneOrd 7 4)) (.split 9 (.split 6 (.split 7 (.split 5 (.leafHT 0 false 0) (.split 2 (.leafHT 0 false 0) (.leafHT 0 false 192))) (.split 8 (.leafHT 0 false 64) (.leafHT 0 false 2))) (.leafHT 0 false 162)) (.split 2 (.pruneOrd 9 2) (.split 8 (.leafHT 0 false 96) (.split 7 (.split 6 (.leafHT 0 false 64) (.pruneOrd 6 7)) (.leafHT 0 false 14)))))) (.pruneOrd 9 2))) (.hole ptree_3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_4 :
    checkCutNonHoles allOrds_4509 faces_4509 (walkB rootBox [(0, true), (1, true)]) 2
      (walkP (mulMask 10 H4509 T4509) [(0, true), (1, true)])
      (walkML (initML H4509) [(0, true), (1, true)])
      (walkML (initML T4509) [(0, true), (1, true)]) pcut_4 = true := by decide
private lemma ok_4 :
    checkChild allOrds_4509 faces_4509 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H4509 T4509) [(0, true)])
      (walkML (initML H4509) [(0, true)])
      (walkML (initML T4509) [(0, true)]) 1 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ok_3⟩⟩)
private def pcut_5 : SWARCut :=
  (.split 0 (.done (.split 2 (.split 5 (.leafHT 0 false 798) (.pruneOrd 5 0)) (.pruneOrd 2 0))) (.split 1 (.split 3 (.split 1 (.done (.leafHT 0 false 420)) (.split 3 (.done (.pruneOrd 1 3)) (.split 0 (.done (.leafHT 0 false 420)) (.split 1 (.done (.split 3 (.leafHT 2 false 420) (.split 0 (.leafHT 1 false 420) (.split 2 (.split 9 (.leafHT 0 false 0) (.pruneOrd 9 2)) (.split 4 (.pruneOrd 2 4) (.split 2 (.leafHT 2 false 160) (.split 4 (.pruneOrd 2 4) (.split 2 (.split 5 (.leafHT 1 false 384) (.leafHT 1 false 384)) (.split 4 (.pruneOrd 2 4) (.split 5 (.leafHT 1 false 384) (.leafHT 2 false 384))))))))))) (.hole pcut_1.toTree))))) (.hole ptree_2)) (.hole pcut_4.toTree)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma non_5 :
    checkCutNonHoles allOrds_4509 faces_4509 rootBox 0 (mulMask 10 H4509 T4509) (initML H4509) (initML T4509) pcut_5 = true := by decide
private lemma ok_root :
    checkSWAR H4509 T4509 allOrds_4509 faces_4509 pcut_5.toTree = true :=
  checkSWAR_of_cut pcut_5 non_5 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩, ok_2⟩, ok_4⟩⟩

theorem t4509_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t4509) : False := by
  apply swar_sub_impossible (symOrds := symOrds_4509) (ord9Steps := ord9_4509)
    (faces := faces_4509) (tr := pcut_5.toTree) ht hr hn h11 hp
  · intro q
    rw [H4509_eq, T4509_eq]
    exact hdom_4509 q
  · exact hord9_4509
  · rw [H4509_eq, T4509_eq]
    exact hfaces_4509
  · rw [H4509_eq, T4509_eq, allOrds_4509_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4509
