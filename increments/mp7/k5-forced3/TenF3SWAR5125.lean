import TenF3SWAR5125Common
import TenF3SWAR5125P0
import TenF3SWAR5125P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t5125 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H5125_eq : assemble ten t5125.rows true = H5125 := by decide
private lemma T5125_eq : assemble ten t5125.rows false = T5125 := by decide

private lemma allOrds_5125_eq :
    symOrds_5125 ++ ord9_5125.map (fun s => (s.u, s.l)) = allOrds_5125 := rfl

private lemma hdom_5125 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H5125) = Bundles.avg q (Bundles.ind ∘ read H5125) ∧
      Bundles.avg q' (Bundles.ind ∘ read T5125) = Bundles.avg q (Bundles.ind ∘ read T5125) ∧
      ∀ s ∈ symOrds_5125, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_5125 : ord9_5125.all (checkOrd9 t5125) = true := by decide

private lemma hfaces_5125 : faces_5125.all (checkFaceSub H5125 T5125) = true := by decide

private lemma ok_4 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)]) 18
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false), (8, false), (1, true), (2, true), (8, true), (0, true), (0, true), (3, true), (5, true), (5, true), (7, true), (7, true), (9, true), (1, false), (9, true)]) 2 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_3⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_5 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, false), (2, false)]) 4
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, false), (2, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, false), (2, false)]) 8 false pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_2⟩⟩⟩⟩, ok_4⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, false)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, false)]) 6 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_12 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true)]) 19
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true), (8, false), (1, true), (2, true), (8, true), (7, true), (0, true), (0, true), (3, false), (5, true), (5, true), (7, true), (9, true), (1, false), (9, true)]) 2 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_11⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_13 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false), (4, true)]) 5
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false), (4, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false), (4, true)]) 8 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_10, ⟨trivial, ⟨trivial, ok_9⟩⟩⟩⟩⟩, trivial⟩, ok_12⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_14 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, false)]) 4
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, false)]) 4 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨ok_13, trivial⟩)
private lemma ok_19 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)]) 17
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false), (0, false), (1, false), (4, true), (5, false), (2, false), (6, false), (9, true)]) 7 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_18, ⟨trivial, ⟨ok_17, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_16⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_20 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false)]) 10
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false), (6, false), (7, true), (5, false)]) 0 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_19, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_21 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)]) 7
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, false)]) 6 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨⟨ok_20, trivial⟩, trivial⟩⟩)
private lemma ok_26 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false)]) 19
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false), (2, false), (1, false), (4, false), (5, false), (9, true), (1, false), (3, true), (6, false)]) 7 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_22, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_23⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_25, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_24⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_27 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false)]) 11
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true), (6, false), (7, true), (0, false), (5, false)]) 2 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨ok_26, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_29 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)]) 7
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true), (2, true), (9, true), (8, true), (4, true)]) 6 false pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ⟨⟨⟨ok_27, trivial⟩, trivial⟩, ok_28⟩⟩)
private lemma ok_31 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false), (3, true)])
      (walkML (initML H5125) [(0, true), (1, false), (3, true)])
      (walkML (initML T5125) [(0, true), (1, false), (3, true)]) 2 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨trivial, ok_15⟩, ⟨ok_30, ⟨⟨ok_21, trivial⟩, ⟨ok_29, trivial⟩⟩⟩⟩)
private lemma ok_32 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H5125 T5125) [(0, true), (1, false)])
      (walkML (initML H5125) [(0, true), (1, false)])
      (walkML (initML T5125) [(0, true), (1, false)]) 3 false pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨ok_5, trivial⟩, ⟨trivial, ok_6⟩⟩)
private lemma ok_33 :
    checkChild allOrds_5125 faces_5125 (walkB rootBox []) 0
      (walkP (mulMask 10 H5125 T5125) [])
      (walkML (initML H5125) [])
      (walkML (initML T5125) []) 0 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨ok_32, ⟨⟨⟨trivial, ok_8⟩, ok_14⟩, ok_31⟩⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H5125 T5125 allOrds_5125 faces_5125 pcut_34.toTree = true :=
  checkSWAR_of_cut pcut_34 non_34 ⟨⟨⟨trivial, ⟨ok_1, ⟨trivial, ok_0⟩⟩⟩, trivial⟩, ok_33⟩

theorem t5125_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t5125) : False := by
  apply swar_sub_impossible (symOrds := symOrds_5125) (ord9Steps := ord9_5125)
    (faces := faces_5125) (tr := pcut_34.toTree) ht hr hn h11 hp
  · intro q
    rw [H5125_eq, T5125_eq]
    exact hdom_5125 q
  · exact hord9_5125
  · rw [H5125_eq, T5125_eq]
    exact hfaces_5125
  · rw [H5125_eq, T5125_eq, allOrds_5125_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR5125
