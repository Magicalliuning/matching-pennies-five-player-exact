import TenF3SWAR7656Common
import TenF3SWAR7656P0
import TenF3SWAR7656P1
import TenF3SWAR7656P2
import TenF3SWAR7656P3
import TenF3SWAR7656P4

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t7656 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H7656_eq : assemble ten t7656.rows true = H7656 := by decide
private lemma T7656_eq : assemble ten t7656.rows false = T7656 := by decide

private lemma allOrds_7656_eq :
    symOrds_7656 ++ ord9_7656.map (fun s => (s.u, s.l)) = allOrds_7656 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_7656 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H7656) = Bundles.avg q (Bundles.ind ∘ read H7656) ∧
      Bundles.avg q' (Bundles.ind ∘ read T7656) = Bundles.avg q (Bundles.ind ∘ read T7656) ∧
      ∀ s ∈ symOrds_7656, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H7656 T7656 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_7656, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_7656 : ord9_7656.all (checkOrd9 t7656) = true := by decide

private lemma hfaces_7656 : faces_7656.all (checkFaceSub H7656 T7656) = true := by decide

private lemma ok_1 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true), (2, true), (0, true)]) 0 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨ok_0, trivial⟩)
private lemma ok_2 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)])
      (walkML (initML H7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)])
      (walkML (initML T7656) [(1, false), (3, false), (1, true), (2, true), (3, true), (1, true), (2, true), (3, true)]) 2 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨trivial, ok_1⟩⟩)
private lemma ok_6 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, false)]) 1
      (walkP (mulMask 10 H7656 T7656) [(1, false)])
      (walkML (initML H7656) [(1, false)])
      (walkML (initML T7656) [(1, false)]) 3 false pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_3, ⟨trivial, ok_2⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true)]) 18
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, false), (1, false), (5, true), (2, false), (0, true), (5, true), (5, true), (1, true), (2, true)]) 7 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_8, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_15 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false)]) 19
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true), (5, true), (1, false), (2, false), (0, true), (4, true), (5, true), (6, false), (7, false)]) 1 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ok_13⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)]) 11
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true), (4, true)]) 5 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_15, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_14⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_17 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false), (0, true), (8, true)]) 4 true pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_12, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, ok_16⟩)
private lemma ok_18 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, false)]) 0 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨⟨⟨ok_10, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_9, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_11⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, ok_17⟩⟩)
private lemma ok_20 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true), (8, true), (3, true), (3, true), (8, true), (8, false)]) 0 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨trivial, ok_19⟩⟩)
private lemma ok_22 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, false), (0, true)]) 4
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, false), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, false), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, false), (0, true)]) 8 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨⟨trivial, ok_7⟩, ⟨⟨trivial, ok_18⟩, ⟨⟨trivial, ok_20⟩, ok_21⟩⟩⟩⟩)
private lemma ok_29 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false)]) 14
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true), (8, false), (4, false), (7, false), (6, false), (9, false)]) 5 false pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_28, ⟨trivial, ⟨trivial, ok_27⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_30 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true), (4, true), (5, true), (8, true)]) 8 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨⟨⟨⟨⟨ok_29, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_32 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false), (9, false), (0, true)]) 4 true pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨ok_26, trivial⟩, ⟨ok_31, ⟨ok_30, trivial⟩⟩⟩)
private lemma ok_36 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, false)]) 4
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, false)]) 9 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨⟨trivial, ok_24⟩, ⟨⟨ok_25, trivial⟩, ok_32⟩⟩)
private lemma ok_38 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false), (2, true)]) 9 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨trivial, ⟨trivial, ⟨trivial, ok_37⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, false)]) 2 true pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ok_38⟩)
private lemma ok_44 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)]) 17
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false)]) 8 false pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_40, trivial⟩⟩, trivial⟩⟩⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_41, trivial⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_43, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨ok_42, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_45 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true)]) 12
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true), (5, true), (8, true)]) 4 false pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨⟨⟨⟨⟨ok_44, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_46 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true)]) 10
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true), (9, false), (4, true)]) 5 true pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨trivial, ⟨ok_45, trivial⟩⟩)
private lemma ok_48 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false), (1, true), (2, true), (3, true)]) 9 false pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨ok_47, ⟨trivial, ok_46⟩⟩)
private lemma ok_50 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, false)]) 5
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, false)]) 1 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ok_39⟩)
private lemma ok_53 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true)]) 17
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, false), (5, true), (3, false), (6, true), (9, true), (9, true), (8, false), (0, true), (5, true)]) 6 true pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_51⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_52, trivial⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_56 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true)]) 19
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, false), (3, false), (7, true), (9, true), (9, true), (8, false), (0, true), (4, true), (6, false), (7, true)]) 9 true pcut_56.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_56 non_56 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_54⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_55, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_59 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false), (7, false), (8, true), (6, false), (7, false)]) 9 false pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_57, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_60 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false)]) 23
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, false), (0, true), (4, true), (5, true), (6, false), (2, true), (3, false)]) 7 false pcut_60.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_60 non_60 ⟨trivial, ⟨⟨⟨ok_59, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_58, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_64 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false)]) 27
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false), (8, true), (6, false), (7, false)]) 9 false pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_62, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_65 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 24
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false), (1, true), (2, true), (0, true), (3, false), (4, true), (5, true), (6, false), (7, false)]) 8 true pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨⟨⟨ok_64, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_63, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_66 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false)]) 16
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true), (5, true), (3, false), (8, false), (4, true), (5, true), (6, false), (7, false)]) 1 true pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨ok_61, trivial⟩, trivial⟩, trivial⟩, ok_65⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_67 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)]) 9
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true), (4, true)]) 5 true pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_60, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, ok_66⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_68 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true)]) 8
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false), (2, false), (8, true)]) 4 true pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_56⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, ok_67⟩)
private lemma ok_70 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)]) 6
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true), (1, false)]) 2 true pcut_70.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_70 non_70 ⟨trivial, ok_69⟩)
private lemma ok_71 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true), (0, true), (0, true)]) 5
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true), (0, true), (0, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true), (0, true), (0, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true), (0, true), (0, true)]) 1 false pcut_71.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_71 non_71 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_53⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩, ok_68⟩⟩, ok_70⟩)
private lemma ok_72 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true), (3, true)]) 3
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true), (3, true)])
      (walkML (initML H7656) [(1, true), (2, true), (3, true)])
      (walkML (initML T7656) [(1, true), (2, true), (3, true)]) 0 true pcut_72.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_72 non_72 ⟨⟨ok_50, ⟨trivial, ⟨ok_49, ⟨ok_48, trivial⟩⟩⟩⟩, ⟨ok_71, trivial⟩⟩)
private lemma ok_73 :
    checkChild allOrds_7656 faces_7656 (walkB rootBox [(1, true), (2, true)]) 2
      (walkP (mulMask 10 H7656 T7656) [(1, true), (2, true)])
      (walkML (initML H7656) [(1, true), (2, true)])
      (walkML (initML T7656) [(1, true), (2, true)]) 3 false pcut_73.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_73 non_73 ⟨ok_23, ⟨trivial, ok_22⟩⟩)
private lemma ok_root :
    checkSWAR H7656 T7656 allOrds_7656 faces_7656 pcut_74.toTree = true :=
  checkSWAR_of_cut pcut_74 non_74 ⟨⟨ok_6, ⟨trivial, ⟨⟨trivial, ok_4⟩, ok_5⟩⟩⟩, ⟨trivial, ⟨ok_73, ⟨⟨ok_36, ⟨ok_35, ⟨ok_34, ⟨trivial, ok_33⟩⟩⟩⟩, ok_72⟩⟩⟩⟩

theorem t7656_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t7656) : False := by
  apply swar_sub_impossible (symOrds := symOrds_7656) (ord9Steps := ord9_7656)
    (faces := faces_7656) (tr := pcut_74.toTree) ht hr hn h11 hp
  · intro q
    rw [H7656_eq, T7656_eq]
    exact hdom_7656 q
  · exact hord9_7656
  · rw [H7656_eq, T7656_eq]
    exact hfaces_7656
  · rw [H7656_eq, T7656_eq, allOrds_7656_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR7656
