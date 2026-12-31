import TenF3SWAR5185Common
import TenF3SWAR5185P0
import TenF3SWAR5185P1
import TenF3SWAR5185P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t5185 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H5185_eq : assemble ten t5185.rows true = H5185 := by decide
private lemma T5185_eq : assemble ten t5185.rows false = T5185 := by decide

private lemma allOrds_5185_eq :
    symOrds_5185 ++ ord9_5185.map (fun s => (s.u, s.l)) = allOrds_5185 := rfl

private lemma hdom_5185 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H5185) = Bundles.avg q (Bundles.ind ∘ read H5185) ∧
      Bundles.avg q' (Bundles.ind ∘ read T5185) = Bundles.avg q (Bundles.ind ∘ read T5185) ∧
      ∀ s ∈ symOrds_5185, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_5185 : ord9_5185.all (checkOrd9 t5185) = true := by decide

private lemma hfaces_5185 : faces_5185.all (checkFaceSub H5185 T5185) = true := by decide

private lemma ok_2 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 24
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true), (8, true), (1, false), (2, true), (3, true), (6, true), (7, true), (9, true), (4, false)]) 5 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_3 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 16
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true), (4, true), (0, true), (2, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 8 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_2, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_4 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true)]) 8
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false), (5, false), (8, false), (2, true), (3, true), (9, true)]) 4 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_6 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, false), (1, false), (4, false)]) 3
      (walkP (mulMask 10 H5185 T5185) [(0, false), (1, false), (4, false)])
      (walkML (initML H5185) [(0, false), (1, false), (4, false)])
      (walkML (initML T5185) [(0, false), (1, false), (4, false)]) 5 false pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩⟩, ok_5⟩)
private lemma ok_9 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true)]) 20
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, false), (3, true)]) 5 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_7, trivial⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_8⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_11 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true)]) 22
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true), (0, true), (8, true), (1, false), (9, true), (2, true), (3, true), (5, true), (7, true)]) 8 false pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨trivial, ok_10⟩⟩)
private lemma ok_12 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true)]) 14
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false), (2, false), (8, false), (5, true), (7, true), (0, true), (2, true), (9, true), (1, true), (3, true), (5, true), (7, true)]) 0 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_9⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_11, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_16 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, false)]) 3
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, false)]) 2 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨ok_15, trivial⟩⟩)
private lemma ok_18 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true)]) 17
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false), (5, true), (7, true), (9, true), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true), (9, true)]) 8 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_17, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_19 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false)]) 7
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, false), (6, true), (8, false)]) 5 true pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_18⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true)]) 14
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false), (6, false), (1, true), (2, true), (0, true), (3, false), (5, true), (7, true)]) 8 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_21, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_23 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false)]) 7
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false), (4, true), (7, true), (8, false)]) 6 false pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_22⟩⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_24 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, false)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, false)]) 4 true pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨trivial, ⟨⟨ok_23, trivial⟩, trivial⟩⟩)
private lemma ok_28 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)]) 17
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)]) 7 false pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_27, ⟨trivial, ⟨ok_26, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_25⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_29 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true)]) 10
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, false), (7, true), (5, false), (8, true)]) 0 false pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_28, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_32 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true)]) 16
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (2, true), (3, true), (7, true), (9, true), (5, true)]) 8 true pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_30, trivial⟩, ok_31⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false)]) 9
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true), (8, false), (5, false)]) 4 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_32⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_34 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true)]) 7
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false), (6, true)]) 8 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨⟨trivial, ok_33⟩, trivial⟩)
private lemma ok_35 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false)]) 6
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, false)]) 6 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨trivial, ⟨⟨trivial, ⟨ok_29, trivial⟩⟩, trivial⟩⟩)
private lemma ok_40 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true)]) 19
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false), (2, false), (5, false), (6, false), (9, true), (6, false), (1, false), (3, true)]) 7 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_36, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_37⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_39, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_38⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_41 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false)]) 12
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true), (8, true), (0, false), (4, false), (1, false), (5, false)]) 2 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_40, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_43 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true)]) 7
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true), (4, true), (7, true)]) 8 true pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨⟨⟨⟨⟨ok_41, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_42⟩)
private lemma ok_44 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true), (9, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true), (9, true)]) 4 true pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨trivial, ⟨trivial, ok_43⟩⟩)
private lemma ok_45 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false), (3, true), (2, true)]) 4
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML H5185) [(0, true), (1, false), (3, true), (2, true)])
      (walkML (initML T5185) [(0, true), (1, false), (3, true), (2, true)]) 9 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨⟨ok_35, ⟨ok_34, trivial⟩⟩, ok_44⟩)
private lemma ok_46 :
    checkChild allOrds_5185 faces_5185 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H5185 T5185) [(0, true), (1, false)])
      (walkML (initML H5185) [(0, true), (1, false)])
      (walkML (initML T5185) [(0, true), (1, false)]) 3 true pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨⟨ok_20, ⟨⟨trivial, ok_19⟩, trivial⟩⟩, ok_24⟩, ⟨trivial, ok_45⟩⟩)
private lemma ok_root :
    checkSWAR H5185 T5185 allOrds_5185 faces_5185 pcut_47.toTree = true :=
  checkSWAR_of_cut pcut_47 non_47 ⟨⟨⟨⟨ok_6, trivial⟩, trivial⟩, trivial⟩, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_13, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_12⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ok_14⟩, ok_16⟩, ok_46⟩, trivial⟩⟩

theorem t5185_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t5185) : False := by
  apply swar_sub_impossible (symOrds := symOrds_5185) (ord9Steps := ord9_5185)
    (faces := faces_5185) (tr := pcut_47.toTree) ht hr hn h11 hp
  · intro q
    rw [H5185_eq, T5185_eq]
    exact hdom_5185 q
  · exact hord9_5185
  · rw [H5185_eq, T5185_eq]
    exact hfaces_5185
  · rw [H5185_eq, T5185_eq, allOrds_5185_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5185
