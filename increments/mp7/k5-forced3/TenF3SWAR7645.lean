import TenF3SWAR7645Common
import TenF3SWAR7645P0
import TenF3SWAR7645P1
import TenF3SWAR7645P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t7645 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H7645_eq : assemble ten t7645.rows true = H7645 := by decide
private lemma T7645_eq : assemble ten t7645.rows false = T7645 := by decide

private lemma allOrds_7645_eq :
    symOrds_7645 ++ ord9_7645.map (fun s => (s.u, s.l)) = allOrds_7645 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private def σ09 : Fin 10 → Fin 10 := ![9, 1, 2, 3, 6, 7, 4, 5, 8, 0]
private lemma hdom_7645 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H7645) = Bundles.avg q (Bundles.ind ∘ read H7645) ∧
      Bundles.avg q' (Bundles.ind ∘ read T7645) = Bundles.avg q (Bundles.ind ∘ read T7645) ∧
      ∀ s ∈ symOrds_7645, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H7645 T7645 σ12 = true := by decide
  have h2 : checkSymPerm H7645 T7645 σ09 = true := by decide
  obtain ⟨q1, hH1, hT1, h1a, h1b, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  obtain ⟨q2, hH2, hT2, h2a, h2b, h2fix⟩ := sym_pair_le (a := 0) (b := 9) h2 (by decide) (by decide) q1
  have h12 : (q2 1 : ℝ) ≤ q2 2 := by
    rw [h2fix 1 (by decide), h2fix 2 (by decide), h1a, h1b]; exact min_le_max
  have h09 : (q2 0 : ℝ) ≤ q2 9 := by rw [h2a, h2b]; exact min_le_max
  refine ⟨q2, hH2.trans hH1, hT2.trans hT1, fun s hs => ?_⟩
  simp only [symOrds_7645, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact h12
  · exact h09

private lemma hord9_7645 : ord9_7645.all (checkOrd9 t7645) = true := by decide

private lemma hfaces_7645 : faces_7645.all (checkFaceSub H7645 T7645) = true := by decide

private lemma ok_1 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true)]) 11
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true), (9, true)]) 0 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ok_0⟩⟩)
private lemma ok_4 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true)])
      (walkML (initML H7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true)])
      (walkML (initML T7645) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true)]) 2 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨ok_3, ⟨ok_2, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩⟩)
private lemma ok_6 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true)]) 9
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true), (2, true), (2, true)]) 0 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩, trivial⟩⟩)
private lemma ok_7 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, false), (1, true)]) 2 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ok_6⟩⟩)
private lemma ok_9 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false), (3, true)]) 1 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ok_8⟩⟩)
private lemma ok_10 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, false)]) 5
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, false)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, false)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, false)]) 3 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨trivial, ok_7⟩⟩)
private lemma ok_12 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, false)]) 1 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ok_11⟩⟩)
private lemma ok_14 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true), (2, true), (3, true), (3, true)]) 1 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨trivial, ⟨trivial, ok_13⟩⟩)
private lemma ok_15 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false), (3, true), (1, true)]) 3
      (walkP (mulMask 10 H7645 T7645) [(1, false), (3, true), (1, true)])
      (walkML (initML H7645) [(1, false), (3, true), (1, true)])
      (walkML (initML T7645) [(1, false), (3, true), (1, true)]) 2 true pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨⟨ok_10, ⟨trivial, ok_9⟩⟩, ⟨⟨trivial, ok_12⟩, ⟨trivial, ok_14⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, false)]) 1
      (walkP (mulMask 10 H7645 T7645) [(1, false)])
      (walkML (initML H7645) [(1, false)])
      (walkML (initML T7645) [(1, false)]) 3 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false)]) 13
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, false), (8, true), (0, true), (9, true), (3, true), (8, false)]) 8 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_18, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨ok_19, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false), (2, true)]) 1 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨trivial, ⟨trivial, ⟨ok_24, trivial⟩⟩⟩)
private lemma ok_26 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)]) 7
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true), (1, false)]) 2 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_17⟩⟩⟩, ok_20⟩, ok_21⟩⟩⟩⟩⟩)
private lemma ok_27 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false), (3, true), (0, true), (9, true)]) 1 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨ok_26, ⟨⟨trivial, ⟨ok_23, ⟨trivial, ok_22⟩⟩⟩, ok_25⟩⟩)
private lemma ok_28 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, false)]) 3
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, false)]) 3 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨trivial, ⟨trivial, ⟨ok_27, trivial⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, false)]) 4
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, false)]) 9 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨ok_30, ⟨ok_29, trivial⟩⟩, ⟨trivial, ok_31⟩⟩)
private lemma ok_38 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false)]) 15
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (7, false)]) 5 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_36⟩⟩⟩⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_37⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_39 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false), (5, true), (6, true)]) 8 true pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_38⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_40 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false)]) 6
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, false)]) 5 true pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨trivial, ⟨trivial, ok_39⟩⟩)
private lemma ok_43 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true)]) 16
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true), (8, true), (1, false), (2, false), (3, false), (0, true), (9, true), (6, false), (4, true)]) 8 false pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_41⟩⟩⟩, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_42⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_44 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true)]) 8
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true), (4, true), (5, false), (7, true)]) 8 true pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_43, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_45 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (9, true)]) 5
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true), (0, true), (9, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true), (0, true), (9, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true), (0, true), (9, true)]) 4 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨⟨trivial, ⟨trivial, ok_44⟩⟩, trivial⟩)
private lemma ok_46 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox [(1, true), (2, true), (3, true)]) 3
      (walkP (mulMask 10 H7645 T7645) [(1, true), (2, true), (3, true)])
      (walkML (initML H7645) [(1, true), (2, true), (3, true)])
      (walkML (initML T7645) [(1, true), (2, true), (3, true)]) 0 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨ok_35, ⟨ok_34, ⟨ok_33, ⟨trivial, ok_32⟩⟩⟩⟩)
private lemma ok_47 :
    checkChild allOrds_7645 faces_7645 (walkB rootBox []) 0
      (walkP (mulMask 10 H7645 T7645) [])
      (walkML (initML H7645) [])
      (walkML (initML T7645) []) 1 true pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨trivial, ⟨⟨trivial, ok_28⟩, ⟨ok_46, ⟨trivial, ⟨⟨trivial, ok_40⟩, ok_45⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H7645 T7645 allOrds_7645 faces_7645 pcut_48.toTree = true :=
  checkSWAR_of_cut pcut_48 non_48 ⟨⟨ok_16, ⟨trivial, ⟨trivial, ok_15⟩⟩⟩, ok_47⟩

theorem t7645_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t7645) : False := by
  apply swar_sub_impossible (symOrds := symOrds_7645) (ord9Steps := ord9_7645)
    (faces := faces_7645) (tr := pcut_48.toTree) ht hr hn h11 hp
  · intro q
    rw [H7645_eq, T7645_eq]
    exact hdom_7645 q
  · exact hord9_7645
  · rw [H7645_eq, T7645_eq]
    exact hfaces_7645
  · rw [H7645_eq, T7645_eq, allOrds_7645_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7645
