import TenSWAR9666Common
import TenSWAR9666P0
import TenSWAR9666P1
import TenSWAR9666P2
import TenSWAR9666P3
import TenSWAR9666P4
import TenSWAR9666P5
import TenSWAR9666P6
import TenSWAR9666P7

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9666 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9666_eq : assemble ten t9666.rows true = H9666 := by decide
private lemma T9666_eq : assemble ten t9666.rows false = T9666 := by decide

private lemma allOrds_9666_eq :
    symOrds_9666 ++ ord9_9666.map (fun s => (s.u, s.l)) = allOrds_9666 := rfl

private def σ03 : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]
private def σ36 : Fin 10 → Fin 10 := ![0, 9, 2, 6, 4, 8, 3, 7, 5, 1]
private def σ67 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_9666 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9666) = Bundles.avg q (Bundles.ind ∘ read H9666) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9666) = Bundles.avg q (Bundles.ind ∘ read T9666) ∧
      ∀ s ∈ symOrds_9666, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9666 T9666 σ03 = true := by decide
  have h2 : checkSymPerm H9666 T9666 σ36 = true := by decide
  have h3 : checkSymPerm H9666 T9666 σ67 = true := by decide
  obtain ⟨q', hH, hT, hab, hbc, hcd⟩ := sym_s4_sort (a := 0) (b := 3) (c := 6) (d := 7)
    h1 h2 h3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9666, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hab
  · exact hbc
  · exact hcd

private lemma hord9_9666 : ord9_9666.all (checkOrd9 t9666) = true := by decide

private lemma hfaces_9666 : faces_9666.all (checkFace H9666 T9666) = true := by decide

private lemma ok_4 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 7
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨ok_3, ⟨ok_2, trivial⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false)]) 6
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, false)]) 3 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_5⟩, ok_6⟩, ⟨trivial, ⟨trivial, ⟨trivial, ok_7⟩⟩⟩⟩⟩⟩)
private lemma ok_15 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true), (3, true)]) 6 true pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨ok_14, trivial⟩⟩)
private lemma ok_16 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false), (6, true), (7, true)]) 3 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨trivial, ok_13⟩, ok_15⟩)
private lemma ok_17 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)]) 7
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, false)]) 6 false pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨trivial, ⟨ok_10, ⟨trivial, ⟨trivial, ok_9⟩⟩⟩⟩)
private lemma ok_21 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, false)]) 6 true pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ok_20⟩⟩)
private lemma ok_23 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true)]) 20
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true), (5, true)]) 8 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_22, trivial⟩⟩⟩⟩)
private lemma ok_24 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)]) 16
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false)]) 4 true pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_23⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) 8 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨trivial, ok_24⟩, trivial⟩)
private lemma ok_26 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (3, true), (6, true), (7, true)]) 1 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨ok_25, trivial⟩, trivial⟩)
private lemma ok_27 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 3 true pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨trivial, ⟨trivial, ⟨trivial, ok_26⟩⟩⟩)
private lemma ok_28 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false), (0, true), (3, true), (6, true), (7, true)]) 5
      (walkP (mulMask 10 H9666 T9666) [(0, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, false), (0, true), (3, true), (6, true), (7, true)]) 0 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨ok_17, ⟨trivial, ⟨⟨⟨trivial, ok_11⟩, ok_12⟩, ok_16⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_19, ⟨trivial, ok_18⟩⟩, ok_21⟩, ok_27⟩⟩⟩⟩)
private lemma ok_29 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9666 T9666) [(0, false)])
      (walkML (initML H9666) [(0, false)])
      (walkML (initML T9666) [(0, false)]) 0 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_4⟩, ok_8⟩, ok_28⟩⟩⟩⟩)
private lemma ok_34 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, false)]) 3 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨trivial, ⟨trivial, ok_32⟩⟩)
private lemma ok_37 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true), (0, true), (3, true), (6, true)]) 7 true pcut_37.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_37 non_37 ⟨trivial, ok_36⟩)
private lemma ok_38 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 8
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, true)]) 0 false pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨ok_34, ⟨trivial, ⟨trivial, ok_33⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 7
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 7 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨ok_31, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_30⟩⟩⟩⟩⟩)
private lemma ok_46 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, false)]) 7 true pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨trivial, ok_45⟩)
private lemma ok_49 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, false)]) 2 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨ok_47, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_48, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_52 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)]) 4 false pcut_52.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_52 non_52 ⟨ok_51, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_50⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_53 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, false)]) 3 true pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨⟨⟨trivial, ok_44⟩, ok_46⟩, ⟨trivial, ⟨⟨trivial, ok_49⟩, ⟨ok_52, trivial⟩⟩⟩⟩)
private lemma ok_56 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, false)]) 7 false pcut_56.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_56 non_56 ⟨trivial, ok_54⟩)
private lemma ok_60 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false), (2, true)]) 8 false pcut_60.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_60 non_60 ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_57⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_61 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, false)]) 2 true pcut_61.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_61 non_61 ⟨ok_60, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_59, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_58⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_65 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) 14
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true), (4, false)]) 8 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_62⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩)
private lemma ok_66 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (1, true)]) 4 false pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨ok_65, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨ok_64, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_63, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_67 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true)]) 6 false pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨ok_56, ⟨trivial, ok_55⟩⟩)
private lemma ok_68 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, true), (7, true)]) 0 false pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨⟨⟨ok_41, ⟨trivial, ok_40⟩⟩, ⟨trivial, ⟨⟨trivial, ok_42⟩, ok_43⟩⟩⟩, ok_53⟩)
private lemma ok_69 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6 true pcut_69.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_69 non_69 ⟨trivial, ⟨ok_68, ⟨trivial, ⟨ok_67, ⟨trivial, ⟨⟨trivial, ok_61⟩, ⟨ok_66, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_73 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 7 false pcut_73.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_73 non_73 ⟨trivial, ok_70⟩)
private lemma ok_76 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6 true pcut_76.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_76 non_76 ⟨trivial, ⟨⟨ok_74, trivial⟩, ⟨ok_75, trivial⟩⟩⟩)
private lemma ok_79 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true)]) 19
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false), (5, false), (4, true), (2, true), (9, true)]) 5 true pcut_79.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_79 non_79 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_77, trivial⟩, ok_78⟩⟩⟩⟩⟩)
private lemma ok_80 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) 15
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true), (4, false), (8, false)]) 5 false pcut_80.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_80 non_80 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_79⟩⟩⟩⟩)
private lemma ok_81 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)]) 13
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (1, true)]) 4 false pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨⟨ok_80, trivial⟩, trivial⟩)
private lemma ok_83 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, false)]) 3 true pcut_83.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_83 non_83 ⟨trivial, ⟨trivial, ⟨ok_82, ⟨ok_81, trivial⟩⟩⟩⟩)
private lemma ok_88 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true), (3, false), (6, false)]) 7 true pcut_88.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_88 non_88 ⟨ok_87, ⟨ok_86, trivial⟩⟩)
private lemma ok_93 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true)]) 9
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false), (3, true), (6, true), (7, true), (0, true)]) 3 false pcut_93.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_93 non_93 ⟨⟨⟨ok_85, ⟨ok_84, trivial⟩⟩, ok_88⟩, ⟨trivial, ⟨ok_90, ⟨ok_89, trivial⟩⟩⟩⟩)
private lemma ok_94 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false)]) 5
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, false)]) 3 true pcut_94.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_94 non_94 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_73, ⟨ok_72, ⟨ok_71, trivial⟩⟩⟩, ok_76⟩, ok_83⟩, ⟨ok_93, ⟨trivial, ⟨trivial, ⟨ok_92, ⟨ok_91, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_96 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 12
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false), (7, false)]) 1 true pcut_96.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_96 non_96 ⟨trivial, ⟨ok_95, trivial⟩⟩)
private lemma ok_99 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 11
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false), (6, false)]) 7 false pcut_99.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_99 non_99 ⟨trivial, ok_96⟩)
private lemma ok_101 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 10
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true), (0, false), (3, false)]) 6 true pcut_101.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_101 non_101 ⟨trivial, ⟨trivial, ok_100⟩⟩)
private lemma ok_103 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, true)]) 0 false pcut_103.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_103 non_103 ⟨⟨⟨ok_99, ⟨ok_98, ⟨trivial, ok_97⟩⟩⟩, ok_101⟩, ⟨trivial, ⟨trivial, ⟨trivial, ok_102⟩⟩⟩⟩)
private lemma ok_104 :
    checkChild allOrds_9666 faces_9666 (walkB rootBox [(0, true), (3, true), (6, true), (7, true)]) 4
      (walkP (mulMask 10 H9666 T9666) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9666) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9666) [(0, true), (3, true), (6, true), (7, true)]) 0 true pcut_104.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_104 non_104 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_103, trivial⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H9666 T9666 allOrds_9666 faces_9666 pcut_105.toTree = true :=
  checkSWAR_of_cut pcut_105 non_105 ⟨⟨⟨trivial, ⟨trivial, ok_0⟩⟩, ok_29⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_39, ⟨ok_38, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_35⟩, ok_37⟩⟩⟩⟩⟩, ok_69⟩, ok_94⟩, ok_104⟩⟩⟩⟩⟩

theorem t9666_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9666) : False := by
  apply swar_impossible (symOrds := symOrds_9666) (ord9Steps := ord9_9666)
    (faces := faces_9666) (tr := pcut_105.toTree) ht hr hn h11 hp
  · intro q
    rw [H9666_eq, T9666_eq]
    exact hdom_9666 q
  · exact hord9_9666
  · rw [H9666_eq, T9666_eq]
    exact hfaces_9666
  · rw [H9666_eq, T9666_eq, allOrds_9666_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9666
