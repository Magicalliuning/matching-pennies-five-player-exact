import TenF3SWAR57Common
import TenF3SWAR57P0
import TenF3SWAR57P1
import TenF3SWAR57P2
import TenF3SWAR57P3
import TenF3SWAR57P4
import TenF3SWAR57P5
import TenF3SWAR57P6
import TenF3SWAR57P7

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t57 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H57_eq : assemble ten t57.rows true = H57 := by decide
private lemma T57_eq : assemble ten t57.rows false = T57 := by decide

private lemma allOrds_57_eq :
    symOrds_57 ++ ord9_57.map (fun s => (s.u, s.l)) = allOrds_57 := rfl

private lemma hdom_57 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H57) = Bundles.avg q (Bundles.ind ∘ read H57) ∧
      Bundles.avg q' (Bundles.ind ∘ read T57) = Bundles.avg q (Bundles.ind ∘ read T57) ∧
      ∀ s ∈ symOrds_57, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_57 : ord9_57.all (checkOrd9 t57) = true := by decide

private lemma hfaces_57 : faces_57.all (checkFaceSub H57 T57) = true := by decide

private lemma ok_1 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (5, false)]) 0 false pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_3 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (9, true), (5, true), (7, true), (0, false)]) 2 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_1, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_2⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_4 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)]) 3 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_3⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_6 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false), (3, false)]) 4
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false), (3, false)])
      (walkML (initML H57) [(0, false), (1, false), (7, false), (3, false)])
      (walkML (initML T57) [(0, false), (1, false), (7, false), (3, false)]) 5 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, false), (7, false)]) 3
      (walkP (mulMask 10 H57 T57) [(0, false), (1, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, false), (7, false)]) 3 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ok_7⟩⟩)
private lemma ok_15 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true)]) 28
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true), (8, true), (3, false), (4, false), (1, true), (5, true)]) 7 true pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_14⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_17 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false), (3, true), (5, true), (8, true), (4, true), (6, true), (5, true), (7, true)]) 8 true pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_15⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_16, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_18 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true), (6, false), (4, false)]) 3 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_17⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_19 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true)]) 14
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (1, true), (9, true), (3, false), (7, true)]) 6 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨⟨trivial, ok_18⟩, trivial⟩)
private lemma ok_21 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 1 true pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨⟨ok_13, trivial⟩, ⟨⟨trivial, ⟨ok_19, trivial⟩⟩, ok_20⟩⟩)
private lemma ok_23 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, false), (1, true)]) 2 false pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨ok_11, ⟨trivial, ok_10⟩⟩⟩)
private lemma ok_28 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true), (1, true)]) 2 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨trivial, ⟨ok_27, ⟨trivial, ok_26⟩⟩⟩)
private lemma ok_29 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true), (9, true), (0, true)]) 1 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨trivial, ⟨trivial, ok_25⟩⟩, ok_28⟩)
private lemma ok_30 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false), (0, false), (2, true)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false), (0, false), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, false), (0, false), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, false), (0, false), (2, true)]) 9 true pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨⟨ok_24, ⟨ok_23, ⟨ok_22, ⟨⟨ok_12, trivial⟩, ok_21⟩⟩⟩⟩, ⟨trivial, ok_29⟩⟩)
private lemma ok_34 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, false)]) 3
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, false)]) 0 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_9⟩⟩⟩⟩, ⟨trivial, ok_30⟩⟩)
private lemma ok_36 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, false), (1, true)]) 2 true pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨trivial, ⟨trivial, ok_35⟩⟩)
private lemma ok_39 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)]) 8 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_38, ⟨trivial, ⟨trivial, ⟨trivial, ok_37⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_40 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true), (6, false), (4, true), (3, true)]) 4 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨ok_39, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_41 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false), (8, true), (5, true)]) 6 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨trivial, ⟨trivial, ⟨ok_40, trivial⟩⟩⟩)
private lemma ok_42 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (7, false)]) 5
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, false), (7, false)]) 8 true pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨trivial, ⟨ok_41, trivial⟩⟩)
private lemma ok_45 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false), (8, false), (0, false), (4, false), (5, true), (6, true), (7, false), (9, true)]) 1 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_44, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_46 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false), (3, true), (1, false), (4, false), (7, false)]) 8 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_45⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_47 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, false), (8, true), (6, true), (5, true), (2, false)]) 3 true pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨⟨⟨⟨ok_46, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false), (3, true), (1, true), (2, false), (5, true), (8, true), (9, true), (4, true)]) 6 true pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_48, trivial⟩, ok_49⟩⟩⟩⟩⟩⟩)
private lemma ok_51 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false), (7, true), (6, false)]) 3 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_50⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_53 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, false)]) 7 false pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_47⟩, trivial⟩⟩⟩⟩)
private lemma ok_57 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true), (2, false), (4, false), (6, true), (5, false), (7, false)]) 9 false pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨ok_56, ⟨trivial, ⟨ok_55, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_54⟩⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_58 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false), (7, false), (5, true), (8, true)]) 2 false pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨⟨trivial, ⟨⟨⟨ok_57, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_59 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, false)]) 7 false pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨trivial, ⟨ok_58, trivial⟩⟩⟩)
private lemma ok_64 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true)]) 17
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false), (2, true)]) 6 true pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_61⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨ok_63, ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_62⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_65 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, false), (2, false), (4, false), (7, false), (0, false)]) 2 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_60⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_71 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false), (5, false), (6, false), (9, false), (0, false), (1, true), (4, false), (7, false), (8, true)]) 2 true pcut_71.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_71 non_71 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_68⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_70, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_69, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_72 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false)]) 15
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true), (3, true), (2, false), (7, false), (4, false)]) 5 false pcut_72.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_72 non_72 ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_67⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_71⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_74 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true), (7, false), (5, true), (8, true)]) 3 false pcut_74.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_74 non_74 ⟨⟨⟨⟨⟨ok_65, ⟨trivial, ok_64⟩⟩, trivial⟩, trivial⟩, trivial⟩, ok_66⟩)
private lemma ok_76 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true)]) 8
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false), (3, true), (6, true)]) 7 false pcut_76.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_76 non_76 ⟨trivial, ⟨ok_75, ⟨ok_74, ⟨⟨⟨⟨ok_72, trivial⟩, trivial⟩, trivial⟩, ok_73⟩⟩⟩⟩)
private lemma ok_77 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false)]) 6
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, false)]) 3 false pcut_77.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_77 non_77 ⟨ok_53, ⟨⟨trivial, ok_51⟩, ok_52⟩⟩)
private lemma ok_80 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false), (3, true), (6, true), (9, true), (5, true)]) 7 true pcut_80.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_80 non_80 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_78, trivial⟩, ok_79⟩⟩⟩⟩⟩⟩)
private lemma ok_81 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false)]) 12
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, false)]) 3 true pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_80⟩⟩⟩⟩)
private lemma ok_84 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false)]) 14
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, false), (5, true), (6, true), (4, false)]) 9 false pcut_84.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_84 non_84 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨⟨ok_83, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_82, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_87 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false), (9, false), (3, true), (6, false), (5, false), (5, false), (6, false), (6, false), (7, true), (8, true), (8, true)]) 1 true pcut_87.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_87 non_87 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_86⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_88 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false)]) 13
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false), (3, true), (5, false), (4, false)]) 9 false pcut_88.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_88 non_88 ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_87⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_90 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, false)]) 3 false pcut_90.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_90 non_90 ⟨⟨trivial, ok_81⟩, ⟨trivial, ⟨⟨ok_84, trivial⟩, ok_85⟩⟩⟩)
private lemma ok_95 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false), (4, false), (8, false), (9, false), (3, false), (5, true), (6, true), (8, false)]) 1 true pcut_95.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_95 non_95 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ok_92⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_94, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_93⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_96 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, false), (5, true), (6, true), (3, false), (8, false)]) 4 false pcut_96.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_96 non_96 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_91⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, ok_95⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_101 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false)]) 23
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true), (4, false), (6, false), (8, true), (9, false), (3, true), (5, false), (6, false)]) 1 true pcut_101.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_101 non_101 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_98⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_100, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_99, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_102 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true)]) 16
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false), (3, true), (5, false), (5, false), (6, false), (8, true)]) 4 false pcut_102.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_102 non_102 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_97⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, ok_101⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_103 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false)]) 11
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true), (7, true), (7, false)]) 3 false pcut_103.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_103 non_103 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_96, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_104 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, false), (2, true)]) 7 false pcut_104.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_104 non_104 ⟨ok_90, ⟨⟨⟨ok_88, trivial⟩, ok_89⟩, trivial⟩⟩)
private lemma ok_108 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, false)]) 3 true pcut_108.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_108 non_108 ⟨trivial, ok_107⟩)
private lemma ok_110 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true)]) 10
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false), (1, true)]) 7 true pcut_110.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_110 non_110 ⟨⟨ok_109, trivial⟩, trivial⟩)
private lemma ok_111 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false)]) 9
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false), (1, true), (4, false)]) 1 false pcut_111.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_111 non_111 ⟨⟨trivial, ok_106⟩, ok_108⟩)
private lemma ok_113 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false)]) 7
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true), (0, false)]) 1 false pcut_113.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_113 non_113 ⟨ok_105, ⟨ok_104, ⟨⟨ok_103, ⟨⟨⟨⟨trivial, ⟨ok_102, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_116 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true)]) 6
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true), (0, false), (4, true)]) 0 true pcut_116.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_116 non_116 ⟨⟨trivial, ok_114⟩, ⟨ok_115, trivial⟩⟩)
private lemma ok_119 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true), (9, true)]) 0 false pcut_119.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_119 non_119 ⟨⟨ok_77, ⟨⟨ok_59, trivial⟩, ⟨ok_76, trivial⟩⟩⟩, ⟨⟨ok_113, ⟨⟨ok_111, ⟨trivial, ok_110⟩⟩, ok_112⟩⟩, ok_116⟩⟩)
private lemma ok_120 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true), (2, true)])
      (walkML (initML H57) [(0, false), (1, true), (2, true)])
      (walkML (initML T57) [(0, false), (1, true), (2, true)]) 9 false pcut_120.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_120 non_120 ⟨⟨⟨trivial, ⟨trivial, ok_36⟩⟩, ok_42⟩, ⟨trivial, ok_43⟩⟩)
private lemma ok_121 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false), (1, true)]) 2
      (walkP (mulMask 10 H57 T57) [(0, false), (1, true)])
      (walkML (initML H57) [(0, false), (1, true)])
      (walkML (initML T57) [(0, false), (1, true)]) 2 true pcut_121.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_121 non_121 ⟨ok_120, ⟨ok_119, ⟨trivial, ⟨⟨trivial, ok_117⟩, ok_118⟩⟩⟩⟩)
private lemma ok_122 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H57 T57) [(0, false)])
      (walkML (initML H57) [(0, false)])
      (walkML (initML T57) [(0, false)]) 1 false pcut_122.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_122 non_122 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩, ok_6⟩, ok_8⟩, trivial⟩)
private lemma ok_127 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 8 false pcut_127.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_127 non_127 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_123, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨ok_124, trivial⟩, trivial⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_126, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_125, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_128 :
    checkChild allOrds_57 faces_57 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)]) 10
      (walkP (mulMask 10 H57 T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML H57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML T57) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)]) 4 false pcut_128.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_128 non_128 ⟨⟨⟨⟨⟨⟨trivial, ⟨ok_127, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_129 :
    checkChild allOrds_57 faces_57 (walkB rootBox []) 0
      (walkP (mulMask 10 H57 T57) [])
      (walkML (initML H57) [])
      (walkML (initML T57) []) 0 true pcut_129.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_129 non_129 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_128, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H57 T57 allOrds_57 faces_57 pcut_130.toTree = true :=
  checkSWAR_of_cut pcut_130 non_130 ⟨⟨ok_122, ⟨⟨ok_34, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_32, ⟨trivial, ok_31⟩⟩⟩, ok_33⟩⟩⟩⟩, ok_121⟩⟩, ok_129⟩

theorem t57_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t57) : False := by
  apply swar_sub_impossible (symOrds := symOrds_57) (ord9Steps := ord9_57)
    (faces := faces_57) (tr := pcut_130.toTree) ht hr hn h11 hp
  · intro q
    rw [H57_eq, T57_eq]
    exact hdom_57 q
  · exact hord9_57
  · rw [H57_eq, T57_eq]
    exact hfaces_57
  · rw [H57_eq, T57_eq, allOrds_57_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR57
