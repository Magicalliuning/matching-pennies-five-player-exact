import TenSWAR9667Common
import TenSWAR9667P0
import TenSWAR9667P1
import TenSWAR9667P2
import TenSWAR9667P3
import TenSWAR9667P4
import TenSWAR9667P5
import TenSWAR9667P6
import TenSWAR9667P7
import TenSWAR9667P8
import TenSWAR9667P9

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9667 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9667_eq : assemble ten t9667.rows true = H9667 := by decide
private lemma T9667_eq : assemble ten t9667.rows false = T9667 := by decide

private lemma allOrds_9667_eq :
    symOrds_9667 ++ ord9_9667.map (fun s => (s.u, s.l)) = allOrds_9667 := rfl

private def σ36 : Fin 10 → Fin 10 := ![0, 9, 2, 6, 4, 8, 3, 7, 5, 1]
private lemma hdom_9667 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9667) = Bundles.avg q (Bundles.ind ∘ read H9667) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9667) = Bundles.avg q (Bundles.ind ∘ read T9667) ∧
      ∀ s ∈ symOrds_9667, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9667 T9667 σ36 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 3) (b := 6) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9667, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_9667 : ord9_9667.all (checkOrd9 t9667) = true := by decide

private lemma hfaces_9667 : faces_9667.all (checkFace H9667 T9667) = true := by decide

private lemma ok_1 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, false), (2, false), (0, true), (1, true)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, false), (2, false), (0, true), (1, true)])
      (walkML (initML H9667) [(0, false), (2, false), (0, true), (1, true)])
      (walkML (initML T9667) [(0, false), (2, false), (0, true), (1, true)]) 5 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩)
private lemma ok_2 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, false), (2, false), (0, true)]) 3
      (walkP (mulMask 10 H9667 T9667) [(0, false), (2, false), (0, true)])
      (walkML (initML H9667) [(0, false), (2, false), (0, true)])
      (walkML (initML T9667) [(0, false), (2, false), (0, true)]) 1 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ok_1⟩)
private lemma ok_4 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false), (8, false), (6, true), (7, true), (1, true), (0, true), (3, true), (6, true), (7, true), (4, true), (9, true), (2, true)]) 8 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_3, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, false), (2, false), (1, false)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, false), (2, false), (1, false)])
      (walkML (initML H9667) [(0, true), (3, false), (2, false), (1, false)])
      (walkML (initML T9667) [(0, true), (3, false), (2, false), (1, false)]) 8 false pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨ok_6, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_5, ⟨trivial, ok_4⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_17 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, false)]) 0 true pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨⟨trivial, ok_15⟩, ⟨trivial, ⟨ok_16, trivial⟩⟩⟩)
private lemma ok_21 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)]) 20
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)]) 9 true pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_20, trivial⟩⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true), (9, false), (4, false)]) 1 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_21⟩⟩⟩⟩)
private lemma ok_23 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (1, false), (2, true)]) 9 false pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨⟨trivial, ok_22⟩, trivial⟩)
private lemma ok_25 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true), (7, true), (0, true)]) 3 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨trivial, ok_19⟩)
private lemma ok_26 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, false), (7, true), (0, true), (3, true), (6, true)]) 7 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨trivial, ok_18⟩, ⟨ok_25, ⟨trivial, ⟨⟨trivial, ⟨ok_23, trivial⟩⟩, ok_24⟩⟩⟩⟩)
private lemma ok_29 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false)]) 13
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true), (1, true), (0, true), (5, true), (5, true), (1, false)]) 2 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_28, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_31 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, false), (6, true)]) 1 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_29⟩, ⟨trivial, ⟨trivial, ok_30⟩⟩⟩⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, false), (5, true), (3, false), (1, true), (5, false), (2, false), (4, false)]) 7 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_34, ⟨trivial, ⟨ok_33, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_32⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_41 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true), (4, true), (4, false)]) 6 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_40, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_39⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_43 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true), (9, true)]) 4 true pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨⟨ok_41, trivial⟩, ok_42⟩)
private lemma ok_44 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false), (8, true)]) 9 true pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨⟨ok_38, ⟨⟨trivial, ⟨⟨⟨⟨ok_35, trivial⟩, trivial⟩, trivial⟩, ok_36⟩⟩, ok_37⟩⟩, ok_43⟩)
private lemma ok_45 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false)]) 6
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, false)]) 8 false pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨trivial, ⟨trivial, ok_31⟩⟩)
private lemma ok_50 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true), (3, false), (4, false)]) 9 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_49, ⟨trivial, ⟨ok_48, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_47⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_51 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, false), (9, true), (5, true), (0, false), (2, false), (8, true)]) 3 false pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨ok_50, trivial⟩, trivial⟩)
private lemma ok_55 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false)]) 17
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true), (4, true), (9, false), (5, true), (3, false), (2, true), (8, false), (4, false), (5, true), (9, false)]) 6 false pcut_55.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_55 non_55 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_54, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_53⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_57 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false), (7, true)]) 4 true pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨ok_55, trivial⟩, trivial⟩⟩, ok_56⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_58 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, false)]) 7 true pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨ok_51, trivial⟩⟩, trivial⟩, ok_52⟩⟩⟩, ok_57⟩)
private lemma ok_64 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true)]) 36
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true), (3, true), (1, true), (2, false), (4, false), (6, true), (7, true), (8, false), (9, true), (0, false), (3, false), (9, false), (1, true)]) 1 true pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_63, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_65 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true)]) 24
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true), (0, true), (5, true)]) 3 true pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_62, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, ⟨⟨⟨⟨trivial, ⟨trivial, ok_64⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_66 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false), (9, false), (8, false), (1, true), (6, true), (7, true)]) 0 false pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_60, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_67 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false)]) 17
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false), (5, true), (3, false)]) 9 false pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_66, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_61, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, ok_65⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_68 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, false)]) 5 true pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨⟨ok_67, trivial⟩, trivial⟩)
private lemma ok_70 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false)]) 18
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, false)]) 9 true pcut_70.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_70 non_70 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_69, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_74 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true)]) 34
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true), (9, true), (3, true), (0, true), (1, false), (2, false), (4, false), (6, true), (8, true), (5, true), (0, true), (0, true)]) 1 false pcut_74.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_74 non_74 ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_73, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_75 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true)]) 23
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false), (0, true), (1, false), (7, false), (7, true), (9, true), (3, false), (5, false), (6, true), (8, true)]) 9 true pcut_75.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_75 non_75 ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_71, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_72, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨ok_74, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_78 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)]) 14
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false), (4, false)]) 0 false pcut_78.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_78 non_78 ⟨trivial, ok_68⟩)
private lemma ok_80 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false)]) 13
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false), (4, false), (2, false)]) 4 false pcut_80.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_80 non_80 ⟨ok_78, ⟨⟨⟨⟨trivial, ok_70⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_75⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, ok_76⟩, ⟨trivial, ok_77⟩⟩⟩)
private lemma ok_82 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true), (5, true), (9, true), (4, false), (2, false)]) 4 false pcut_82.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_82 non_82 ⟨⟨ok_80, ⟨trivial, ok_79⟩⟩, ⟨ok_81, trivial⟩⟩)
private lemma ok_84 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true), (8, true)]) 5 false pcut_84.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_84 non_84 ⟨trivial, ⟨ok_59, trivial⟩⟩)
private lemma ok_85 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true)]) 6
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, false), (1, true)]) 8 true pcut_85.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_85 non_85 ⟨ok_84, ⟨ok_83, ⟨⟨⟨ok_82, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_89 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false), (6, false), (0, true), (1, false), (5, false), (7, true), (8, true), (9, true)]) 3 false pcut_89.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_89 non_89 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_86⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_90 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false)]) 15
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false), (4, true), (8, true), (9, true), (4, false), (1, false), (5, false), (5, false)]) 6 false pcut_90.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_90 non_90 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_89, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_88, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨ok_87, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_92 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, false)]) 4 true pcut_92.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_92 non_92 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_90, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_91⟩⟩⟩)
private lemma ok_96 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false)]) 21
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true), (7, true), (4, false), (5, true), (8, false), (5, true), (8, false), (9, false), (9, false), (6, false), (1, true), (8, false)]) 9 false pcut_96.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_96 non_96 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_93⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_95, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_94, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_98 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true), (4, true), (0, true)]) 7 true pcut_98.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_98 non_98 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨ok_96, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, ⟨trivial, ok_97⟩⟩)
private lemma ok_99 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false), (1, true)]) 4 true pcut_99.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_99 non_99 ⟨trivial, ⟨trivial, ok_98⟩⟩)
private lemma ok_100 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, false), (2, false)]) 1 true pcut_100.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_100 non_100 ⟨trivial, ok_99⟩)
private lemma ok_103 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, false)]) 9 true pcut_103.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_103 non_103 ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_102, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_101⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_107 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false)]) 20
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, false), (4, true), (9, true), (1, false), (1, false), (5, false), (5, false), (8, true), (4, false), (5, false)]) 8 true pcut_107.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_107 non_107 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_104, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_105, trivial⟩⟩, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_106⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_109 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false)]) 22
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, false), (8, false), (9, false), (1, true), (4, true), (5, true), (5, true), (5, true), (8, false), (8, false), (9, false)]) 9 false pcut_109.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_109 non_109 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_108⟩⟩⟩⟩⟩⟩)
private lemma ok_113 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true)]) 19
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, false), (2, false), (1, true), (4, true), (8, false), (9, false), (5, true), (1, true), (4, false), (5, true), (5, true)]) 8 false pcut_113.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_113 non_113 ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_110, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_111⟩, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_112⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_116 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)]) 16
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false), (1, true), (5, true), (8, true), (4, true)]) 9 true pcut_116.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_116 non_116 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_114, trivial⟩, ok_115⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_117 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false)]) 12
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false), (9, false), (4, false)]) 1 true pcut_117.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_117 non_117 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_116⟩⟩⟩⟩)
private lemma ok_120 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false)]) 10
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true), (1, false)]) 9 true pcut_120.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_120 non_120 ⟨ok_119, trivial⟩)
private lemma ok_122 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true)]) 9
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false), (0, true)]) 1 true pcut_122.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_122 non_122 ⟨ok_121, trivial⟩)
private lemma ok_123 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)]) 8
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, false)]) 0 false pcut_123.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_123 non_123 ⟨⟨⟨⟨trivial, ok_103⟩, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ok_107⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_109, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_113, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_126 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false)]) 11
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true), (7, true), (7, false), (0, false), (2, false)]) 4 true pcut_126.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_126 non_126 ⟨ok_125, trivial⟩)
private lemma ok_129 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true)]) 7
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true), (3, true), (6, true)]) 7 false pcut_129.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_129 non_129 ⟨ok_123, ⟨⟨⟨⟨trivial, ok_117⟩, ok_118⟩, ok_120⟩, ok_122⟩⟩)
private lemma ok_130 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (2, true)]) 5
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true), (2, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true), (2, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true), (2, true)]) 3 true pcut_130.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_130 non_130 ⟨trivial, ⟨ok_129, ⟨⟨⟨⟨⟨trivial, ok_124⟩, ok_126⟩, trivial⟩, ok_127⟩, ok_128⟩⟩⟩)
private lemma ok_131 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true), (7, true)]) 4
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true), (7, true)]) 2 false pcut_131.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_131 non_131 ⟨⟨ok_45, ⟨trivial, ok_44⟩⟩, ⟨⟨⟨ok_46, trivial⟩, ok_58⟩, ok_85⟩⟩)
private lemma ok_132 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true), (3, true), (6, true)]) 3
      (walkP (mulMask 10 H9667 T9667) [(0, true), (3, true), (6, true)])
      (walkML (initML H9667) [(0, true), (3, true), (6, true)])
      (walkML (initML T9667) [(0, true), (3, true), (6, true)]) 7 false pcut_132.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_132 non_132 ⟨⟨trivial, ok_12⟩, ⟨ok_27, ⟨⟨ok_13, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, ok_14⟩, ok_17⟩, ok_26⟩⟩⟩⟩⟩)
private lemma ok_133 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H9667 T9667) [(0, true)])
      (walkML (initML H9667) [(0, true)])
      (walkML (initML T9667) [(0, true)]) 3 false pcut_133.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_133 non_133 ⟨⟨⟨ok_8, ⟨trivial, ⟨trivial, ⟨trivial, ok_7⟩⟩⟩⟩, ⟨ok_11, ⟨ok_10, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_9, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_134 :
    checkChild allOrds_9667 faces_9667 (walkB rootBox []) 0
      (walkP (mulMask 10 H9667 T9667) [])
      (walkML (initML H9667) [])
      (walkML (initML T9667) []) 0 false pcut_134.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_134 non_134 ⟨⟨trivial, ⟨trivial, ok_2⟩⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H9667 T9667 allOrds_9667 faces_9667 pcut_135.toTree = true :=
  checkSWAR_of_cut pcut_135 non_135 ⟨ok_134, ⟨ok_133, ⟨trivial, ⟨ok_132, ⟨ok_131, ⟨⟨⟨⟨trivial, ok_92⟩, ok_100⟩, trivial⟩, ok_130⟩⟩⟩⟩⟩⟩

theorem t9667_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9667) : False := by
  apply swar_impossible (symOrds := symOrds_9667) (ord9Steps := ord9_9667)
    (faces := faces_9667) (tr := pcut_135.toTree) ht hr hn h11 hp
  · intro q
    rw [H9667_eq, T9667_eq]
    exact hdom_9667 q
  · exact hord9_9667
  · rw [H9667_eq, T9667_eq]
    exact hfaces_9667
  · rw [H9667_eq, T9667_eq, allOrds_9667_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9667
