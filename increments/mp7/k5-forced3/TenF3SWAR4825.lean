import TenF3SWAR4825Common
import TenF3SWAR4825P0
import TenF3SWAR4825P1
import TenF3SWAR4825P2
import TenF3SWAR4825P3
import TenF3SWAR4825P4
import TenF3SWAR4825P5

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t4825 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H4825_eq : assemble ten t4825.rows true = H4825 := by decide
private lemma T4825_eq : assemble ten t4825.rows false = T4825 := by decide

private lemma allOrds_4825_eq :
    symOrds_4825 ++ ord9_4825.map (fun s => (s.u, s.l)) = allOrds_4825 := rfl

private lemma hdom_4825 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H4825) = Bundles.avg q (Bundles.ind ∘ read H4825) ∧
      Bundles.avg q' (Bundles.ind ∘ read T4825) = Bundles.avg q (Bundles.ind ∘ read T4825) ∧
      ∀ s ∈ symOrds_4825, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_4825 : ord9_4825.all (checkOrd9 t4825) = true := by decide

private lemma hfaces_4825 : faces_4825.all (checkFaceSub H4825 T4825) = true := by decide

private lemma ok_2 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, false), (1, false), (8, true)]) 3
      (walkP (mulMask 10 H4825 T4825) [(0, false), (1, false), (8, true)])
      (walkML (initML H4825) [(0, false), (1, false), (8, true)])
      (walkML (initML T4825) [(0, false), (1, false), (8, true)]) 4 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ok_0⟩)
private lemma ok_6 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)]) 18
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)]) 2 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_5⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_7 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false), (2, false)]) 4
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false), (2, false)]) 8 false pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩⟩, ok_6⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, false)]) 2 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ok_8⟩⟩)
private lemma ok_11 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, false), (7, true), (4, true)]) 8 false pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_10, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, false)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, false)]) 7 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨ok_12, ⟨ok_11, trivial⟩⟩)
private lemma ok_16 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false)]) 11
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, false), (6, true), (8, false), (2, true), (5, true), (9, true), (0, true), (3, false)]) 7 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_14, trivial⟩⟩⟩, trivial⟩, ok_15⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false), (3, true), (6, false)]) 7 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨trivial, ⟨trivial, ok_19⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, false)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, false)]) 3 false pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨ok_18, trivial⟩)
private lemma ok_26 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false)]) 13
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, false), (5, true), (6, true), (0, false), (1, false), (7, false)]) 7 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_25, ⟨trivial, ⟨ok_24, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_23⟩⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_31 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true)]) 27
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, true), (9, true)]) 6 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_29, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true)]) 22
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false), (7, true), (0, true), (4, true)]) 3 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_32, ⟨ok_31, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_30, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_34 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false)]) 19
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true), (0, false), (5, false), (1, false), (5, false), (8, true), (9, false), (1, false), (2, true), (4, true), (5, false)]) 7 true pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_27⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_28, trivial⟩⟩⟩⟩⟩, ok_33⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true)]) 9
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false), (4, true), (7, true)]) 0 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_34⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_36 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false), (3, false)]) 4 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_26, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_38 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, false)]) 3 false pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨ok_36, ⟨trivial, ⟨ok_35, trivial⟩⟩⟩)
private lemma ok_42 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false)]) 16
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false), (1, false), (6, true), (7, false), (2, false), (4, false)]) 5 false pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_41, ⟨trivial, ⟨ok_40, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_39⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩)
private lemma ok_43 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false)]) 11
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, false), (5, true), (9, false)]) 1 false pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨trivial, ⟨⟨⟨⟨ok_42, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_47 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false)]) 16
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false)]) 7 false pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_46, ⟨trivial, ⟨ok_45, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_44, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_48 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)]) 11
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false)]) 1 false pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨trivial, ⟨⟨⟨⟨ok_47, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_49 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)]) 8
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false)]) 7 false pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨trivial, ⟨⟨ok_43, trivial⟩, trivial⟩⟩)
private lemma ok_54 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true)]) 17
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false), (9, true)]) 8 true pcut_54.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_54 non_54 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_51⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨ok_53, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_52, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_55 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false)]) 16
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, false), (7, false), (9, false), (1, false), (7, false), (4, false), (1, false)]) 9 false pcut_55.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_55 non_55 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_50⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_61 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false)]) 21
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false), (0, false), (7, false), (8, false), (3, false), (1, false), (2, true), (5, true), (7, false)]) 0 true pcut_61.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_61 non_61 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ok_58⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_60, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_59⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_62 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false)]) 13
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true), (6, true), (9, false), (1, false), (7, false)]) 0 false pcut_62.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_62 non_62 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_57⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_61⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_64 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true)]) 9
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, true), (5, true)]) 6 false pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨⟨⟨⟨⟨⟨⟨ok_55, ⟨trivial, ok_54⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_56⟩, trivial⟩)
private lemma ok_66 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)]) 7
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)]) 6 false pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨ok_49, ⟨⟨⟨ok_48, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_71 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true)]) 16
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false), (0, true)]) 8 true pcut_71.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_71 non_71 ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_68⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_70, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_69⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_72 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false)]) 15
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, false), (0, false), (1, false), (5, false), (6, false), (1, false)]) 0 false pcut_72.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_72 non_72 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_67, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_78 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true)]) 27
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, false), (2, true), (7, true), (8, false), (9, true)]) 6 false pcut_78.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_78 non_78 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_76, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_81 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false)]) 30
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, false), (0, false), (3, false)]) 9 false pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_80, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_83 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false)]) 29
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true), (3, true), (2, true), (7, true), (8, false), (9, true), (6, true), (0, false)]) 3 false pcut_83.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_83 non_83 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_82, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_84 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true)]) 22
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true), (0, true), (4, true)]) 3 false pcut_84.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_84 non_84 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_78, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_77, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_85 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true)]) 20
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (1, false), (2, true), (5, false), (7, true)]) 0 true pcut_85.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_85 non_85 ⟨trivial, ⟨ok_84, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_79, trivial⟩, ⟨⟨⟨⟨ok_81, trivial⟩, trivial⟩, trivial⟩, ⟨⟨ok_83, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_86 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false)]) 15
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true), (0, false), (1, false), (3, false), (5, false), (8, false)]) 9 false pcut_86.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_86 non_86 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_74, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_75, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩, ok_85⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_87 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true)]) 10
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false), (4, true)]) 0 false pcut_87.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_87 non_87 ⟨⟨⟨⟨⟨ok_86, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_88 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false)]) 9
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (7, true), (5, false)]) 4 false pcut_88.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_88 non_88 ⟨⟨⟨⟨⟨⟨ok_72, ⟨trivial, ok_71⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_73⟩)
private lemma ok_90 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true)]) 6
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true)]) 4 true pcut_90.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_90 non_90 ⟨ok_89, ⟨⟨ok_88, ⟨ok_87, trivial⟩⟩, trivial⟩⟩)
private lemma ok_91 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true), (2, true), (9, true)]) 8 false pcut_91.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_91 non_91 ⟨ok_38, ⟨ok_37, trivial⟩⟩)
private lemma ok_92 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false), (3, true)])
      (walkML (initML H4825) [(0, true), (1, false), (3, true)])
      (walkML (initML T4825) [(0, true), (1, false), (3, true)]) 2 true pcut_92.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_92 non_92 ⟨⟨ok_22, ⟨⟨ok_20, trivial⟩, ok_21⟩⟩, ⟨ok_91, ⟨⟨ok_66, ⟨ok_65, ⟨ok_64, ⟨⟨⟨⟨ok_62, trivial⟩, trivial⟩, trivial⟩, ok_63⟩⟩⟩⟩, ok_90⟩⟩⟩)
private lemma ok_93 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H4825 T4825) [(0, true), (1, false)])
      (walkML (initML H4825) [(0, true), (1, false)])
      (walkML (initML T4825) [(0, true), (1, false)]) 3 true pcut_93.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_93 non_93 ⟨⟨⟨trivial, ok_13⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_16⟩, trivial⟩⟩⟩⟩⟩, ⟨ok_17, trivial⟩⟩⟩, ok_92⟩)
private lemma ok_94 :
    checkChild allOrds_4825 faces_4825 (walkB rootBox []) 0
      (walkP (mulMask 10 H4825 T4825) [])
      (walkML (initML H4825) [])
      (walkML (initML T4825) []) 0 true pcut_94.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_94 non_94 ⟨⟨⟨⟨ok_7, trivial⟩, ok_9⟩, ok_93⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H4825 T4825 allOrds_4825 faces_4825 pcut_95.toTree = true :=
  checkSWAR_of_cut pcut_95 non_95 ⟨⟨⟨ok_3, ⟨ok_2, ⟨trivial, ⟨ok_1, trivial⟩⟩⟩⟩, trivial⟩, ok_94⟩

theorem t4825_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t4825) : False := by
  apply swar_sub_impossible (symOrds := symOrds_4825) (ord9Steps := ord9_4825)
    (faces := faces_4825) (tr := pcut_95.toTree) ht hr hn h11 hp
  · intro q
    rw [H4825_eq, T4825_eq]
    exact hdom_4825 q
  · exact hord9_4825
  · rw [H4825_eq, T4825_eq]
    exact hfaces_4825
  · rw [H4825_eq, T4825_eq, allOrds_4825_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR4825
