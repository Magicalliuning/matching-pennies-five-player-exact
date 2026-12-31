import TenF3SWAR3760Common
import TenF3SWAR3760P0
import TenF3SWAR3760P1
import TenF3SWAR3760P2
import TenF3SWAR3760P3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3760 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3760_eq : assemble ten t3760.rows true = H3760 := by decide
private lemma T3760_eq : assemble ten t3760.rows false = T3760 := by decide

private lemma allOrds_3760_eq :
    symOrds_3760 ++ ord9_3760.map (fun s => (s.u, s.l)) = allOrds_3760 := rfl

private lemma hdom_3760 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3760) = Bundles.avg q (Bundles.ind ∘ read H3760) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3760) = Bundles.avg q (Bundles.ind ∘ read T3760) ∧
      ∀ s ∈ symOrds_3760, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_3760 : ord9_3760.all (checkOrd9 t3760) = true := by decide

private lemma hfaces_3760 : faces_3760.all (checkFaceSub H3760 T3760) = true := by decide

private lemma ok_1 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false)]) 30
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true), (3, true), (6, true), (0, false), (1, true), (2, true), (7, true), (8, true), (9, true), (4, true), (1, true), (5, false), (7, true), (8, true), (9, true), (3, false), (4, false), (0, false), (1, true), (2, true), (5, false)]) 7 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_0, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_3 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true)]) 10
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, false), (3, false), (6, false), (4, false), (5, false), (7, true), (8, true), (9, true)]) 3 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_1⟩, trivial⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_2⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_7 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false), (2, true)]) 1 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨ok_6, trivial⟩⟩)
private lemma ok_12 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 1 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ok_11⟩⟩)
private lemma ok_17 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)]) 1 false pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨trivial, ok_13⟩)
private lemma ok_18 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)]) 9 false pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ok_12⟩)
private lemma ok_19 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true)]) 2 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨⟨trivial, ok_8⟩, ⟨ok_10, ⟨trivial, ok_9⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true)]) 1 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨⟨trivial, ok_5⟩, ok_7⟩⟩)
private lemma ok_26 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)]) 13
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)]) 5 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_25, ⟨trivial, ⟨trivial, ok_24⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_27 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false), (8, true), (3, false)]) 5 true pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨⟨⟨ok_26, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_28 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true), (4, true), (6, false)]) 8 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨trivial, ok_27⟩, trivial⟩)
private lemma ok_30 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true)]) 5
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false), (0, true)]) 4 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨trivial, ⟨ok_22, ⟨ok_21, trivial⟩⟩⟩)
private lemma ok_31 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, false)]) 0 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨trivial, ok_4⟩, ⟨ok_20, ⟨ok_19, ⟨ok_18, ⟨ok_17, ⟨ok_16, ⟨ok_15, ⟨trivial, ok_14⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false), (2, true)]) 9 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨ok_34, trivial⟩)
private lemma ok_36 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, false)]) 2 true pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨ok_35, trivial⟩)
private lemma ok_38 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true)]) 20
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false), (7, true), (8, true), (5, false), (3, true), (6, true), (7, true), (8, true), (9, true)]) 4 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_37⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_39 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false)]) 12
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, false), (3, false), (6, false), (4, false)]) 7 true pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_38⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_41 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true), (2, true)]) 9 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨trivial, ok_40⟩)
private lemma ok_42 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (1, true)]) 2 false pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨⟨⟨⟨trivial, ok_39⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_43 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true)]) 1 true pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨ok_42, ⟨ok_41, trivial⟩⟩)
private lemma ok_44 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 1 false pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨⟨ok_33, ⟨trivial, ok_32⟩⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)]) 7
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true)]) 1 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ⟨ok_46, trivial⟩⟩)
private lemma ok_51 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 1 false pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨trivial, ⟨trivial, ok_45⟩⟩, trivial⟩)
private lemma ok_53 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true)]) 2 true pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨trivial, ok_52⟩)
private lemma ok_55 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true), (9, true)]) 0 false pcut_55.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_55 non_55 ⟨⟨ok_44, ⟨⟨trivial, ok_36⟩, ok_43⟩⟩, ⟨ok_51, ⟨ok_50, ⟨ok_49, ⟨⟨trivial, ok_47⟩, ok_48⟩⟩⟩⟩⟩)
private lemma ok_56 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true), (2, true)])
      (walkML (initML H3760) [(0, false), (1, true), (2, true)])
      (walkML (initML T3760) [(0, false), (1, true), (2, true)]) 9 false pcut_56.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_56 non_56 ⟨ok_31, ⟨ok_30, ⟨⟨⟨⟨⟨trivial, ok_23⟩, trivial⟩, trivial⟩, ok_28⟩, ok_29⟩⟩⟩)
private lemma ok_57 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, false), (1, true)]) 2
      (walkP (mulMask 10 H3760 T3760) [(0, false), (1, true)])
      (walkML (initML H3760) [(0, false), (1, true)])
      (walkML (initML T3760) [(0, false), (1, true)]) 2 false pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_61 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)]) 23
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false), (5, false), (8, false), (6, false), (3, false), (7, false), (9, false), (4, true), (2, true)]) 5 true pcut_61.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_61 non_61 ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨ok_60, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_62 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)]) 15
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false), (5, true), (4, false), (7, false), (9, false)]) 5 false pcut_62.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_62 non_62 ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨ok_58, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_59⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ok_61⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_63 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false)]) 11
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true), (6, false), (8, true), (3, false)]) 5 true pcut_63.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_63 non_63 ⟨⟨⟨⟨ok_62, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_64 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true)]) 8
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (4, true)]) 6 false pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨trivial, ⟨⟨trivial, ok_63⟩, trivial⟩⟩)
private lemma ok_65 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true)]) 6
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true)]) 9 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨trivial, ⟨ok_64, trivial⟩⟩)
private lemma ok_66 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true), (0, false)]) 4
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true), (0, false)]) 1 true pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨trivial, ⟨ok_65, trivial⟩⟩)
private lemma ok_67 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox [(0, true), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H3760 T3760) [(0, true), (1, true), (2, true)])
      (walkML (initML H3760) [(0, true), (1, true), (2, true)])
      (walkML (initML T3760) [(0, true), (1, true), (2, true)]) 0 false pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨trivial, ok_66⟩)
private lemma ok_68 :
    checkChild allOrds_3760 faces_3760 (walkB rootBox []) 0
      (walkP (mulMask 10 H3760 T3760) [])
      (walkML (initML H3760) [])
      (walkML (initML T3760) []) 0 false pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨trivial, ⟨ok_57, ⟨ok_56, ⟨ok_55, ⟨ok_54, ⟨trivial, ok_53⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H3760 T3760 allOrds_3760 faces_3760 pcut_69.toTree = true :=
  checkSWAR_of_cut pcut_69 non_69 ⟨ok_68, ⟨trivial, ⟨trivial, ⟨ok_67, trivial⟩⟩⟩⟩

theorem t3760_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3760) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3760) (ord9Steps := ord9_3760)
    (faces := faces_3760) (tr := pcut_69.toTree) ht hr hn h11 hp
  · intro q
    rw [H3760_eq, T3760_eq]
    exact hdom_3760 q
  · exact hord9_3760
  · rw [H3760_eq, T3760_eq]
    exact hfaces_3760
  · rw [H3760_eq, T3760_eq, allOrds_3760_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3760
