import TenSWAR9673Common
import TenSWAR9673P0
import TenSWAR9673P1
import TenSWAR9673P2
import TenSWAR9673P3
import TenSWAR9673P4
import TenSWAR9673P5
import TenSWAR9673P6

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9673 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9673_eq : assemble ten t9673.rows true = H9673 := by decide
private lemma T9673_eq : assemble ten t9673.rows false = T9673 := by decide

private lemma allOrds_9673_eq :
    symOrds_9673 ++ ord9_9673.map (fun s => (s.u, s.l)) = allOrds_9673 := rfl

private def σ03 : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]
private def σ67 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_9673 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9673) = Bundles.avg q (Bundles.ind ∘ read H9673) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9673) = Bundles.avg q (Bundles.ind ∘ read T9673) ∧
      ∀ s ∈ symOrds_9673, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9673 T9673 σ03 = true := by decide
  have h2 : checkSymPerm H9673 T9673 σ67 = true := by decide
  obtain ⟨q1, hH1, hT1, h1a, h1b, _⟩ := sym_pair_le (a := 0) (b := 3) h1 (by decide) (by decide) q
  obtain ⟨q2, hH2, hT2, h2a, h2b, h2fix⟩ := sym_pair_le (a := 6) (b := 7) h2 (by decide) (by decide) q1
  have h03 : (q2 0 : ℝ) ≤ q2 3 := by
    rw [h2fix 0 (by decide), h2fix 3 (by decide), h1a, h1b]; exact min_le_max
  have h67 : (q2 6 : ℝ) ≤ q2 7 := by rw [h2a, h2b]; exact min_le_max
  refine ⟨q2, hH2.trans hH1, hT2.trans hT1, fun s hs => ?_⟩
  simp only [symOrds_9673, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact h03
  · exact h67

private lemma hord9_9673 : ord9_9673.all (checkOrd9 t9673) = true := by decide

private lemma hfaces_9673 : faces_9673.all (checkFace H9673 T9673) = true := by decide

private lemma ok_2 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 8 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_0, trivial⟩, ok_1⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_3 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true)])
      (walkML (initML H9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true)])
      (walkML (initML T9673) [(0, false), (8, false), (4, false), (5, false), (3, true), (6, true), (7, true), (4, true), (0, true)]) 3 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_2⟩⟩⟩⟩⟩)
private lemma ok_7 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, false), (8, false)]) 2
      (walkP (mulMask 10 H9673 T9673) [(0, false), (8, false)])
      (walkML (initML H9673) [(0, false), (8, false)])
      (walkML (initML T9673) [(0, false), (8, false)]) 4 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_6⟩⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, false), (8, false), (9, false)]) 5
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, false), (8, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, false), (8, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, false), (8, false), (9, false)]) 2 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ok_8⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true), (0, false), (5, false), (8, true), (3, false), (1, false)]) 9 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨⟨trivial, ⟨trivial, ⟨⟨ok_12, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_11⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_14 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true)]) 12
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true), (6, true), (7, true), (5, false), (9, true), (4, true)]) 0 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨trivial, ⟨⟨⟨ok_13, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_15 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, false), (2, true)]) 6 true pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_14, trivial⟩⟩⟩, trivial⟩⟩)
private lemma ok_19 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false), (8, true), (3, false), (2, false), (6, true)]) 9 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨⟨⟨trivial, ⟨ok_18, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_17⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_20 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false)]) 13
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false), (7, true), (5, true), (4, false), (9, true), (0, false), (4, false)]) 8 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨⟨trivial, ⟨ok_19, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_22 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, false)]) 7 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ok_20⟩, trivial⟩, trivial⟩⟩, ok_21⟩⟩)
private lemma ok_25 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false), (4, true), (0, false), (3, true), (6, true), (7, true), (9, true), (5, true)]) 8 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_23, trivial⟩, ok_24⟩⟩⟩⟩⟩)
private lemma ok_26 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, false), (5, false)]) 4 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_25⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, false), (0, false), (1, false), (6, false), (3, true), (4, true)]) 9 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_30, ⟨trivial, ⟨ok_29, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_28, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_38 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false)]) 35
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true), (0, true), (4, true), (1, true), (2, true), (3, true), (5, false), (7, true), (8, false), (9, false), (6, true), (0, false), (1, false), (6, false)]) 2 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨ok_37, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true)]) 22
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false), (1, false), (5, false), (2, true), (3, true), (7, true)]) 0 true pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_35⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_36⟩⟩, trivial⟩, trivial⟩⟩, ⟨⟨⟨⟨trivial, ok_38⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_40 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false)]) 17
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false), (4, true), (6, false)]) 1 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_34⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, ok_39⟩⟩⟩⟩, trivial⟩)
private lemma ok_41 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)]) 15
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false), (0, false)]) 4 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨ok_40, trivial⟩, trivial⟩)
private lemma ok_43 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false), (9, false), (8, false), (9, false)]) 0 false pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨trivial, ok_41⟩)
private lemma ok_46 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false)]) 11
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true), (5, true), (9, false), (8, false)]) 9 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨⟨ok_43, ⟨trivial, ⟨ok_42, trivial⟩⟩⟩, ok_44⟩, ok_45⟩)
private lemma ok_47 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true), (4, true)]) 5 false pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_31, trivial⟩⟩⟩, trivial⟩, ok_32⟩, ok_33⟩)
private lemma ok_48 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false), (1, true), (2, true)]) 4 false pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨⟨trivial, ok_26⟩, ⟨ok_27, trivial⟩⟩)
private lemma ok_49 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, false)]) 5
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, false)]) 1 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨trivial, ok_22⟩, ⟨ok_48, ⟨ok_47, ⟨⟨⟨ok_46, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_51 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false)]) 18
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true), (6, false), (8, false), (2, true), (4, true), (4, true), (5, false), (1, false), (5, false), (9, true), (7, false)]) 0 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_50⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_52 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, false), (2, true)]) 6 false pcut_52.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_52 non_52 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ok_51⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_54 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, false), (1, true), (2, false), (7, false), (6, false), (8, false), (1, true), (3, true), (4, false), (0, true), (1, true)]) 2 false pcut_54.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_54 non_54 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_53⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_61 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false), (7, false)]) 8 false pcut_61.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_61 non_61 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_58, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_56⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨ok_57, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_63 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false)]) 8
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, false)]) 7 true pcut_63.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_63 non_63 ⟨trivial, ⟨⟨ok_62, trivial⟩, trivial⟩⟩)
private lemma ok_67 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, false), (3, true)]) 4 false pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_65⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_73 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true)]) 16
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false), (0, true), (3, true)]) 1 true pcut_73.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_73 non_73 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_72, ⟨⟨⟨⟨trivial, ⟨trivial, ok_71⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_74 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false)]) 14
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false), (3, false)]) 0 true pcut_74.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_74 non_74 ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_70, ⟨⟨⟨⟨⟨ok_69, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, ok_73⟩⟩)
private lemma ok_76 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false)]) 13
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true), (8, false), (0, false)]) 3 true pcut_76.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_76 non_76 ⟨ok_75, trivial⟩)
private lemma ok_77 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true)]) 11
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true), (6, true), (7, true)]) 8 false pcut_77.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_77 non_77 ⟨⟨⟨⟨ok_68, ⟨ok_67, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_66, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, ok_74⟩, ok_76⟩, trivial⟩)
private lemma ok_78 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true)]) 9
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false), (6, true), (7, true)]) 6 false pcut_78.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_78 non_78 ⟨trivial, ⟨ok_64, trivial⟩⟩)
private lemma ok_79 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false)]) 7
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true), (9, true), (8, false)]) 6 true pcut_79.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_79 non_79 ⟨trivial, ⟨ok_78, ⟨trivial, ⟨ok_77, trivial⟩⟩⟩⟩)
private lemma ok_80 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (8, true)]) 5
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true), (8, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true), (8, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true), (8, true)]) 9 false pcut_80.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_80 non_80 ⟨⟨trivial, ⟨ok_52, trivial⟩⟩, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_54, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, ok_55⟩, trivial⟩⟩)
private lemma ok_81 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true), (6, true), (7, true)]) 4
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9673) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9673) [(0, true), (3, true), (6, true), (7, true)]) 8 true pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨ok_80, ⟨⟨⟨⟨ok_61, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_59⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_60⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ok_63⟩, ok_79⟩, trivial⟩⟩)
private lemma ok_82 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox [(0, true), (3, true)]) 2
      (walkP (mulMask 10 H9673 T9673) [(0, true), (3, true)])
      (walkML (initML H9673) [(0, true), (3, true)])
      (walkML (initML T9673) [(0, true), (3, true)]) 6 false pcut_82.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_82 non_82 ⟨⟨⟨trivial, ok_9⟩, trivial⟩, trivial⟩)
private lemma ok_83 :
    checkChild allOrds_9673 faces_9673 (walkB rootBox []) 0
      (walkP (mulMask 10 H9673 T9673) [])
      (walkML (initML H9673) [])
      (walkML (initML T9673) []) 0 false pcut_83.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_83 non_83 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩⟩, ok_4⟩, ok_7⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H9673 T9673 allOrds_9673 faces_9673 pcut_84.toTree = true :=
  checkSWAR_of_cut pcut_84 non_84 ⟨ok_83, ⟨trivial, ⟨ok_82, ⟨trivial, ⟨⟨⟨ok_16, ⟨⟨ok_10, trivial⟩, ok_15⟩⟩, ok_49⟩, ok_81⟩⟩⟩⟩⟩

theorem t9673_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9673) : False := by
  apply swar_impossible (symOrds := symOrds_9673) (ord9Steps := ord9_9673)
    (faces := faces_9673) (tr := pcut_84.toTree) ht hr hn h11 hp
  · intro q
    rw [H9673_eq, T9673_eq]
    exact hdom_9673 q
  · exact hord9_9673
  · rw [H9673_eq, T9673_eq]
    exact hfaces_9673
  · rw [H9673_eq, T9673_eq, allOrds_9673_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9673
