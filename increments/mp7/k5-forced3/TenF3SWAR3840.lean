import TenF3SWAR3840Common
import TenF3SWAR3840P0
import TenF3SWAR3840P1
import TenF3SWAR3840P2
import TenF3SWAR3840P3
import TenF3SWAR3840P4
import TenF3SWAR3840P5
import TenF3SWAR3840P6
import TenF3SWAR3840P7

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3840 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3840_eq : assemble ten t3840.rows true = H3840 := by decide
private lemma T3840_eq : assemble ten t3840.rows false = T3840 := by decide

private lemma allOrds_3840_eq :
    symOrds_3840 ++ ord9_3840.map (fun s => (s.u, s.l)) = allOrds_3840 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_3840 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3840) = Bundles.avg q (Bundles.ind ∘ read H3840) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3840) = Bundles.avg q (Bundles.ind ∘ read T3840) ∧
      ∀ s ∈ symOrds_3840, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H3840 T3840 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_3840, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_3840 : ord9_3840.all (checkOrd9 t3840) = true := by decide

private lemma hfaces_3840 : faces_3840.all (checkFaceSub H3840 T3840) = true := by decide

private lemma ok_4 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false)]) 18
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true), (3, true), (1, true), (2, true), (6, true), (8, true), (9, true), (5, true), (4, false)]) 7 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨ok_0, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ok_1⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_2⟩, trivial⟩⟩⟩, trivial⟩⟩, ok_3⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_5 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true), (7, false), (6, true), (8, true), (9, true)]) 3 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_4⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_6 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, false), (3, false), (4, false), (5, false), (2, true)]) 7 false pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false), (1, true), (2, true)]) 1 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ok_8⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, false)]) 1 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_7⟩⟩, ok_9⟩⟩)
private lemma ok_14 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, false)]) 2 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨trivial, ok_11⟩, ⟨ok_13, ⟨trivial, ok_12⟩⟩⟩)
private lemma ok_18 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, false)]) 1 false pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ok_15⟩)
private lemma ok_23 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true), (9, true)]) 1 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨ok_22, ⟨⟨ok_21, trivial⟩, trivial⟩⟩⟩)
private lemma ok_24 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false), (9, true), (1, true), (2, true)]) 9 false pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨ok_18, ⟨trivial, ⟨ok_17, ⟨⟨ok_16, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, false)]) 5
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, false)]) 9 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨trivial, ok_10⟩)
private lemma ok_29 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, false), (1, true)]) 0 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ok_28⟩)
private lemma ok_33 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true), (1, true)]) 2 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨ok_32, trivial⟩)
private lemma ok_34 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true), (9, true)]) 1 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨trivial, ⟨ok_30, trivial⟩⟩)
private lemma ok_35 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, false), (2, true)]) 9 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨trivial, ok_26⟩, ⟨⟨trivial, ok_27⟩, ok_29⟩⟩)
private lemma ok_41 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, false), (1, true), (2, true)]) 9 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨trivial, ok_40⟩, trivial⟩)
private lemma ok_46 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false)]) 19
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false)]) 5 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨⟨⟨⟨ok_45, ⟨trivial, ok_44⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_47 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (3, false), (4, true)]) 5 true pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨trivial, ⟨⟨⟨⟨ok_46, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_49 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)]) 9 false pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨trivial, ⟨trivial, ok_47⟩⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false), (0, true)]) 1 true pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ⟨ok_49, ⟨⟨trivial, ok_48⟩, trivial⟩⟩⟩)
private lemma ok_51 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, false)]) 0 false pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨ok_38, ⟨ok_37, trivial⟩⟩, ⟨trivial, ⟨⟨ok_39, trivial⟩, ok_41⟩⟩⟩)
private lemma ok_55 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, false)]) 2 true pcut_55.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_55 non_55 ⟨⟨trivial, ok_53⟩, ⟨ok_54, trivial⟩⟩)
private lemma ok_57 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true)]) 24
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false), (8, false), (6, true), (7, false), (5, true), (5, true), (8, true), (6, true), (4, false), (5, true), (6, true)]) 7 false pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_56⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_59 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, false)]) 8 true pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_58, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_61 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false)]) 24
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false), (4, true), (5, false), (8, false), (6, false), (4, true), (7, true), (8, true), (7, true), (5, false), (4, true), (6, false)]) 3 true pcut_61.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_61 non_61 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_60, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_63 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, false), (3, false)]) 4 true pcut_63.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_63 non_63 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ok_61⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_62⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_66 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false), (8, false)]) 6 true pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_65, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_68 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false), (9, true), (3, false)]) 8 true pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨trivial, ok_67⟩)
private lemma ok_69 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, false)]) 9 true pcut_69.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_69 non_69 ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_64⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, ok_66⟩, ok_68⟩, trivial⟩)
private lemma ok_74 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true), (9, false), (3, false)]) 4 true pcut_74.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_74 non_74 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_72⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, ok_73⟩, trivial⟩)
private lemma ok_76 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) 11
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true), (0, true)]) 9 true pcut_76.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_76 non_76 ⟨⟨ok_75, trivial⟩, trivial⟩)
private lemma ok_77 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true), (1, true), (2, true)]) 0 true pcut_77.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_77 non_77 ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_70, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, ok_71⟩, ok_74⟩, trivial⟩, ok_76⟩)
private lemma ok_78 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true), (9, true)]) 1 false pcut_78.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_78 non_78 ⟨⟨trivial, ok_52⟩, ok_55⟩)
private lemma ok_79 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true), (1, true), (2, true)]) 9 false pcut_79.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_79 non_79 ⟨ok_51, ⟨⟨ok_43, ⟨⟨ok_42, trivial⟩, trivial⟩⟩, ok_50⟩⟩)
private lemma ok_80 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (0, true)]) 5
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false), (0, true)]) 1 false pcut_80.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_80 non_80 ⟨ok_36, ⟨ok_35, ⟨ok_34, ⟨⟨ok_31, trivial⟩, ok_33⟩⟩⟩⟩)
private lemma ok_81 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, false)]) 0 false pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨ok_25, ⟨⟨trivial, ok_14⟩, ⟨trivial, ⟨ok_24, ⟨⟨ok_20, ⟨ok_19, trivial⟩⟩, ok_23⟩⟩⟩⟩⟩)
private lemma ok_84 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false)]) 20
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false), (3, true), (6, true), (8, true), (9, true), (5, true), (4, false)]) 7 true pcut_84.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_84 non_84 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_82, trivial⟩, ok_83⟩⟩⟩⟩⟩)
private lemma ok_85 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false)]) 14
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false), (7, false), (5, false), (6, true), (8, true), (4, false)]) 3 true pcut_85.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_85 non_85 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_84⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_86 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (3, false)]) 7 false pcut_86.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_86 non_86 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_85⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_87 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 2 true pcut_87.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_87 non_87 ⟨⟨ok_86, trivial⟩, trivial⟩)
private lemma ok_90 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 1 false pcut_90.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_90 non_90 ⟨trivial, ok_88⟩)
private lemma ok_92 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)]) 9 false pcut_92.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_92 non_92 ⟨ok_90, ⟨trivial, ⟨ok_89, trivial⟩⟩⟩)
private lemma ok_93 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 1 false pcut_93.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_93 non_93 ⟨trivial, ok_87⟩)
private lemma ok_97 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)]) 1 false pcut_97.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_97 non_97 ⟨trivial, ok_95⟩)
private lemma ok_99 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 1 true pcut_99.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_99 non_99 ⟨trivial, ⟨⟨ok_97, ⟨trivial, ⟨⟨ok_96, trivial⟩, trivial⟩⟩⟩, ok_98⟩⟩)
private lemma ok_100 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, false)]) 0 true pcut_100.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_100 non_100 ⟨⟨trivial, ⟨ok_94, trivial⟩⟩, ok_99⟩)
private lemma ok_103 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) 0 true pcut_103.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_103 non_103 ⟨trivial, ok_102⟩)
private lemma ok_107 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false), (9, false)]) 1 false pcut_107.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_107 non_107 ⟨trivial, ok_105⟩)
private lemma ok_109 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, false)]) 9 true pcut_109.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_109 non_109 ⟨ok_108, trivial⟩)
private lemma ok_111 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true)]) 5
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true), (9, true), (0, true)]) 1 true pcut_111.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_111 non_111 ⟨trivial, ⟨⟨⟨ok_107, ⟨trivial, ⟨ok_106, trivial⟩⟩⟩, ok_109⟩, ok_110⟩⟩)
private lemma ok_112 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H3840 T3840) [(0, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, false), (1, true), (2, true)]) 9 true pcut_112.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_112 non_112 ⟨⟨⟨ok_93, ⟨trivial, ⟨ok_92, ⟨ok_91, trivial⟩⟩⟩⟩, ok_100⟩, ⟨⟨ok_104, ⟨⟨trivial, ok_101⟩, ok_103⟩⟩, ok_111⟩⟩)
private lemma ok_117 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true), (9, false)]) 1 true pcut_117.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_117 non_117 ⟨⟨ok_114, trivial⟩, ⟨⟨ok_115, trivial⟩, ok_116⟩⟩)
private lemma ok_118 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true)]) 6
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, false), (2, true)]) 9 false pcut_118.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_118 non_118 ⟨trivial, ok_117⟩)
private lemma ok_123 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false), (2, true), (0, false)]) 9 false pcut_123.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_123 non_123 ⟨ok_121, trivial⟩)
private lemma ok_125 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false)]) 8
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, false)]) 2 true pcut_125.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_125 non_125 ⟨⟨ok_123, ⟨trivial, ok_122⟩⟩, ⟨ok_124, trivial⟩⟩)
private lemma ok_129 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)]) 24
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true), (4, false), (6, false), (7, false), (5, false), (8, false), (3, false), (6, false), (7, false)]) 4 true pcut_129.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_129 non_129 ⟨⟨⟨ok_127, trivial⟩, trivial⟩, ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨ok_128, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_130 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true)]) 16
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false), (4, true), (5, true), (8, true)]) 4 false pcut_130.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_130 non_130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, ok_126⟩, trivial⟩, trivial⟩, ok_129⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_131 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false)]) 13
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false), (9, false), (9, false), (3, false)]) 4 true pcut_131.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_131 non_131 ⟨trivial, ⟨trivial, ⟨ok_130, trivial⟩⟩⟩)
private lemma ok_134 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false)]) 10
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (0, false)]) 9 false pcut_134.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_134 non_134 ⟨⟨⟨trivial, ok_131⟩, trivial⟩, ⟨ok_132, trivial⟩⟩)
private lemma ok_137 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 0 false pcut_137.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_137 non_137 ⟨ok_134, ⟨ok_133, trivial⟩⟩)
private lemma ok_138 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)]) 7
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false), (1, true), (2, true), (9, false)]) 1 false pcut_138.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_138 non_138 ⟨⟨⟨ok_119, trivial⟩, ok_120⟩, ok_125⟩)
private lemma ok_140 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox [(0, true), (1, true), (2, true), (0, false)]) 4
      (walkP (mulMask 10 H3840 T3840) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML H3840) [(0, true), (1, true), (2, true), (0, false)])
      (walkML (initML T3840) [(0, true), (1, true), (2, true), (0, false)]) 1 false pcut_140.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_140 non_140 ⟨⟨⟨trivial, ok_113⟩, trivial⟩, ⟨ok_118, trivial⟩⟩)
private lemma ok_142 :
    checkChild allOrds_3840 faces_3840 (walkB rootBox []) 0
      (walkP (mulMask 10 H3840 T3840) [])
      (walkML (initML H3840) [])
      (walkML (initML T3840) []) 0 false pcut_142.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_142 non_142 ⟨⟨⟨⟨⟨trivial, ⟨ok_6, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨⟨ok_81, ⟨ok_80, ⟨trivial, ⟨ok_79, ⟨ok_78, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_57, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, ok_59⟩, ok_63⟩, trivial⟩, ok_69⟩, ok_77⟩⟩⟩⟩⟩⟩⟩, ok_112⟩⟩⟩)
private lemma ok_root :
    checkSWAR H3840 T3840 allOrds_3840 faces_3840 pcut_143.toTree = true :=
  checkSWAR_of_cut pcut_143 non_143 ⟨ok_142, ⟨trivial, ⟨trivial, ⟨⟨ok_140, ⟨trivial, ⟨⟨ok_138, ⟨trivial, ⟨ok_137, ⟨⟨ok_135, trivial⟩, ok_136⟩⟩⟩⟩, ⟨⟨⟨ok_139, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨ok_141, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩

theorem t3840_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3840) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3840) (ord9Steps := ord9_3840)
    (faces := faces_3840) (tr := pcut_143.toTree) ht hr hn h11 hp
  · intro q
    rw [H3840_eq, T3840_eq]
    exact hdom_3840 q
  · exact hord9_3840
  · rw [H3840_eq, T3840_eq]
    exact hfaces_3840
  · rw [H3840_eq, T3840_eq, allOrds_3840_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3840
