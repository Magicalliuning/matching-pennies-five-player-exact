import TenSWAR8947Common
import TenSWAR8947P0
import TenSWAR8947P1
import TenSWAR8947P2
import TenSWAR8947P3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t8947 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H8947_eq : assemble ten t8947.rows true = H8947 := by decide
private lemma T8947_eq : assemble ten t8947.rows false = T8947 := by decide

private lemma allOrds_8947_eq :
    symOrds_8947 ++ ord9_8947.map (fun s => (s.u, s.l)) = allOrds_8947 := rfl

private def σ8947 : Fin 10 → Fin 10 := ![3, 5, 4, 0, 2, 1, 7, 6, 8, 9]
private lemma hdom_8947 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H8947) = Bundles.avg q (Bundles.ind ∘ read H8947) ∧
      Bundles.avg q' (Bundles.ind ∘ read T8947) = Bundles.avg q (Bundles.ind ∘ read T8947) ∧
      ∀ s ∈ symOrds_8947, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H8947 T8947 σ8947 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 6) (b := 7) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_8947, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_8947 : ord9_8947.all (checkOrd9 t8947) = true := by decide

private lemma hfaces_8947 : faces_8947.all (checkFace H8947 T8947) = true := by decide

private lemma ok_2 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, false), (0, true), (2, true)]) 4
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, false), (0, true), (2, true)])
      (walkML (initML H8947) [(0, false), (4, false), (0, true), (2, true)])
      (walkML (initML T8947) [(0, false), (4, false), (0, true), (2, true)]) 3 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_1, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_5 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, false), (4, true)]) 2
      (walkP (mulMask 10 H8947 T8947) [(0, false), (4, true)])
      (walkML (initML H8947) [(0, false), (4, true)])
      (walkML (initML T8947) [(0, false), (4, true)]) 0 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_3⟩, ok_4⟩⟩⟩)
private lemma ok_7 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, false), (3, false), (2, true), (3, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, false), (3, false), (2, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, false), (3, false), (2, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, false), (3, false), (2, true), (3, true)]) 4 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ⟨trivial, ok_6⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, false), (3, true)]) 3
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, false), (3, true)])
      (walkML (initML H8947) [(0, true), (2, false), (3, true)])
      (walkML (initML T8947) [(0, true), (2, false), (3, true)]) 4 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ok_8⟩)
private lemma ok_15 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true)]) 12
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, true), (8, true), (9, true), (0, false), (2, false), (9, true)]) 7 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_14, ⟨⟨trivial, ⟨ok_13, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_12⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_18 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false)]) 6
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false)]) 7 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨ok_15, trivial⟩⟩, ok_16⟩, ok_17⟩⟩⟩)
private lemma ok_24 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false)]) 17
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, false), (7, true), (0, false), (5, false), (6, true), (7, true), (8, true), (3, false), (1, false), (5, false)]) 9 false pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_23, ⟨trivial, ⟨trivial, ⟨ok_22, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true)]) 26
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false), (4, true), (5, false), (6, true), (7, true), (0, true), (4, true)]) 3 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨ok_30, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_29, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_32 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false)]) 20
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false), (3, false), (8, false), (5, false), (6, true), (7, true), (1, false), (2, true), (5, false), (9, false), (1, false)]) 4 true pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_27, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_28, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, ok_31⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false)]) 10
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true), (8, true), (7, true), (0, false)]) 3 false pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ok_32⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_35 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true)]) 7
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false), (9, true), (6, true)]) 8 true pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨trivial, ⟨⟨ok_33, trivial⟩, ok_34⟩⟩)
private lemma ok_37 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, false)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, false)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, false)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, false)]) 9 true pcut_37.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_37 non_37 ⟨ok_36, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_24, trivial⟩, trivial⟩, trivial⟩, ok_25⟩⟩⟩⟩, trivial⟩, ok_26⟩⟩, ok_35⟩⟩)
private lemma ok_41 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true)]) 29
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true), (2, true), (1, true), (3, true), (4, false), (5, false), (9, true)]) 7 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_40, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_42 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true)]) 23
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true), (0, true), (6, false), (8, true)]) 2 true pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_41⟩⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_43 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true)]) 20
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true), (6, false), (3, true), (7, false), (1, true), (8, true), (9, true)]) 0 false pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_38⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_44 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true)]) 14
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true), (0, false), (2, false), (4, false), (9, true), (1, true)]) 6 false pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_43, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_39⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩, ok_42⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_45 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)]) 9
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true), (7, true)]) 0 false pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨⟨⟨trivial, ⟨trivial, ⟨ok_44, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_46 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true)]) 8
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true), (5, false), (9, true), (8, true)]) 7 true pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨ok_45, trivial⟩)
private lemma ok_49 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true), (1, true)]) 5
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true), (1, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true), (1, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true), (1, true)]) 5 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨ok_48, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true), (4, true)]) 4
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true), (4, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true), (4, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true), (4, true)]) 1 true pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨⟨ok_47, ⟨trivial, ⟨trivial, ok_46⟩⟩⟩, ok_49⟩)
private lemma ok_51 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true), (3, true)]) 3
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true), (3, true)])
      (walkML (initML H8947) [(0, true), (2, true), (3, true)])
      (walkML (initML T8947) [(0, true), (2, true), (3, true)]) 4 false pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨trivial, ⟨⟨trivial, ok_18⟩, trivial⟩⟩)
private lemma ok_52 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true), (2, true)]) 2
      (walkP (mulMask 10 H8947 T8947) [(0, true), (2, true)])
      (walkML (initML H8947) [(0, true), (2, true)])
      (walkML (initML T8947) [(0, true), (2, true)]) 3 false pcut_52.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_52 non_52 ⟨trivial, ⟨⟨trivial, ok_10⟩, ⟨trivial, ok_11⟩⟩⟩)
private lemma ok_53 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H8947 T8947) [(0, true)])
      (walkML (initML H8947) [(0, true)])
      (walkML (initML T8947) [(0, true)]) 2 false pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_7⟩⟩⟩, ⟨trivial, ok_9⟩⟩)
private lemma ok_54 :
    checkChild allOrds_8947 faces_8947 (walkB rootBox []) 0
      (walkP (mulMask 10 H8947 T8947) [])
      (walkML (initML H8947) [])
      (walkML (initML T8947) []) 0 false pcut_54.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_54 non_54 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_2⟩⟩⟩, ⟨trivial, ok_5⟩⟩)
private lemma ok_root :
    checkSWAR H8947 T8947 allOrds_8947 faces_8947 pcut_55.toTree = true :=
  checkSWAR_of_cut pcut_55 non_55 ⟨ok_54, ⟨ok_53, ⟨ok_52, ⟨ok_51, ⟨⟨⟨⟨⟨⟨trivial, ok_19⟩, trivial⟩, ok_20⟩, ok_21⟩, ok_37⟩, ok_50⟩⟩⟩⟩⟩

theorem t8947_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t8947) : False := by
  apply swar_impossible (symOrds := symOrds_8947) (ord9Steps := ord9_8947)
    (faces := faces_8947) (tr := pcut_55.toTree) ht hr hn h11 hp
  · intro q
    rw [H8947_eq, T8947_eq]
    exact hdom_8947 q
  · exact hord9_8947
  · rw [H8947_eq, T8947_eq]
    exact hfaces_8947
  · rw [H8947_eq, T8947_eq, allOrds_8947_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR8947
