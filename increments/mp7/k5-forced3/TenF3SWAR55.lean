import TenF3SWAR55Common
import TenF3SWAR55P0
import TenF3SWAR55P1
import TenF3SWAR55P2
import TenF3SWAR55P3
import TenF3SWAR55P4
import TenF3SWAR55P5
import TenF3SWAR55P6
import TenF3SWAR55P7
import TenF3SWAR55P8
import TenF3SWAR55P9
import TenF3SWAR55P10
import TenF3SWAR55P11
import TenF3SWAR55P12
import TenF3SWAR55P13

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t55 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H55_eq : assemble ten t55.rows true = H55 := by decide
private lemma T55_eq : assemble ten t55.rows false = T55 := by decide

private lemma allOrds_55_eq :
    symOrds_55 ++ ord9_55.map (fun s => (s.u, s.l)) = allOrds_55 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_55 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H55) = Bundles.avg q (Bundles.ind ∘ read H55) ∧
      Bundles.avg q' (Bundles.ind ∘ read T55) = Bundles.avg q (Bundles.ind ∘ read T55) ∧
      ∀ s ∈ symOrds_55, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H55 T55 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_55, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_55 : ord9_55.all (checkOrd9 t55) = true := by decide

private lemma hfaces_55 : faces_55.all (checkFaceSub H55 T55) = true := by decide

private lemma ok_6 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, false)]) 2 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨⟨trivial, ok_3⟩, ⟨ok_5, ⟨trivial, ok_4⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, false)]) 9 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨⟨trivial, ok_7⟩, ⟨ok_9, ⟨trivial, ok_8⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, false)]) 9 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ok_12⟩)
private lemma ok_18 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false)]) 26
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true), (7, true), (4, true), (6, true), (8, true), (3, false), (5, false)]) 2 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_17⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true)]) 20
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true), (5, true)]) 7 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_18⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_19⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_21 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)]) 16
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)]) 3 true pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_20⟩⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true), (9, true), (3, false)]) 6 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨⟨⟨trivial, ok_21⟩, trivial⟩, trivial⟩)
private lemma ok_23 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true), (2, true)]) 9 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨⟨trivial, ok_22⟩, trivial⟩)
private lemma ok_24 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true), (9, true)]) 2 false pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨ok_15, ⟨trivial, ok_14⟩⟩)
private lemma ok_25 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨ok_24, ⟨⟨ok_16, trivial⟩, ok_23⟩⟩)
private lemma ok_26 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, false), (1, true)]) 2 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨trivial, ok_10⟩)
private lemma ok_28 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false), (2, true)]) 9 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨trivial, ok_27⟩)
private lemma ok_29 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, false)]) 2 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ok_28⟩)
private lemma ok_31 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, false)]) 9 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨trivial, ok_30⟩)
private lemma ok_35 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true), (9, true)]) 2 true pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨trivial, ok_34⟩)
private lemma ok_36 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true), (1, true), (2, true)]) 9 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨trivial, ok_32⟩)
private lemma ok_37 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (0, true)]) 1 true pcut_37.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_37 non_37 ⟨⟨trivial, ok_31⟩, ⟨ok_36, ⟨⟨trivial, ok_33⟩, ok_35⟩⟩⟩)
private lemma ok_38 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)]) 0 false pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨⟨⟨trivial, ⟨trivial, ok_2⟩⟩, ok_6⟩, ⟨ok_26, ⟨⟨⟨trivial, ok_11⟩, ok_13⟩, ok_25⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true)]) 5
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, false), (1, true), (2, true)]) 9 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_1, trivial⟩⟩⟩⟩⟩)
private lemma ok_44 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false), (1, true), (2, true)]) 9 true pcut_44.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_44 non_44 ⟨trivial, ok_43⟩)
private lemma ok_46 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true), (9, true), (0, false)]) 1 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨trivial, ⟨trivial, ⟨trivial, ok_41⟩⟩⟩)
private lemma ok_48 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false), (0, true), (1, true), (2, true)]) 5
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false), (0, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, false), (0, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, false), (0, true), (1, true), (2, true)]) 9 true pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨⟨ok_46, ⟨ok_45, ⟨⟨trivial, ok_42⟩, ok_44⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ok_47⟩⟩⟩⟩)
private lemma ok_49 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, false)]) 2
      (walkP (mulMask 10 H55 T55) [(0, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, false)]) 0 false pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩, ⟨ok_40, ⟨ok_39, ⟨ok_38, ⟨⟨trivial, ok_29⟩, ok_37⟩⟩⟩⟩⟩)
private lemma ok_57 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true), (9, true)]) 0 false pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨⟨trivial, ok_53⟩, ⟨ok_55, ⟨trivial, ok_54⟩⟩⟩)
private lemma ok_58 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true), (2, true)]) 9 true pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨ok_57, ⟨trivial, ok_56⟩⟩)
private lemma ok_59 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, false), (9, true)]) 2 false pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨ok_50, trivial⟩⟩)
private lemma ok_65 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true), (2, true)]) 1 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨trivial, ⟨ok_62, trivial⟩⟩)
private lemma ok_66 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, false), (0, true)]) 2 true pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨ok_65, ⟨⟨ok_63, trivial⟩, ⟨trivial, ok_64⟩⟩⟩)
private lemma ok_72 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false), (9, true)]) 0 true pcut_72.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_72 non_72 ⟨trivial, ok_71⟩)
private lemma ok_73 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)]) 9 false pcut_73.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_73 non_73 ⟨trivial, ok_67⟩)
private lemma ok_81 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false)]) 19
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true), (5, true), (7, false), (4, false), (6, false), (7, false), (9, false)]) 5 false pcut_81.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_81 non_81 ⟨trivial, ⟨⟨⟨⟨⟨ok_80, ⟨trivial, ok_79⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_82 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true)]) 13
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true), (3, true), (6, false), (4, true), (8, true)]) 5 true pcut_82.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_82 non_82 ⟨⟨⟨⟨⟨⟨ok_81, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_83 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, true)]) 3 true pcut_83.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_83 non_83 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_82⟩⟩⟩, trivial⟩)
private lemma ok_84 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 1 false pcut_84.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_84 non_84 ⟨⟨ok_73, ⟨⟨ok_70, ⟨ok_69, ⟨trivial, ok_68⟩⟩⟩, ok_72⟩⟩, ⟨trivial, ok_74⟩⟩)
private lemma ok_85 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, false)]) 1 false pcut_85.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_85 non_85 ⟨⟨ok_60, ⟨ok_59, ⟨⟨⟨trivial, ok_51⟩, ok_52⟩, ok_58⟩⟩⟩, ⟨⟨trivial, ok_61⟩, ok_66⟩⟩)
private lemma ok_90 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, false)]) 1 false pcut_90.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_90 non_90 ⟨ok_87, ⟨trivial, ok_86⟩⟩)
private lemma ok_97 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true), (3, true), (8, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true), (3, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true), (3, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true), (3, true), (8, true)]) 7 false pcut_97.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_97 non_97 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_95⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_98 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false), (2, true), (9, true)]) 3 false pcut_98.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_98 non_98 ⟨ok_94, trivial⟩)
private lemma ok_99 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) 2 true pcut_99.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_99 non_99 ⟨⟨trivial, ok_93⟩, ⟨ok_98, ⟨trivial, ⟨ok_97, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_96⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_103 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false)]) 13
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, false)]) 6 false pcut_103.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_103 non_103 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_101⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_105 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, false), (7, true), (4, true), (5, false), (3, false), (5, false), (6, false)]) 21
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, false), (7, true), (4, true), (5, false), (3, false), (5, false), (6, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, false), (7, true), (4, true), (5, false), (3, false), (5, false), (6, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, false), (7, true), (4, true), (5, false), (3, false), (5, false), (6, false)]) 4 true pcut_105.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_105 non_105 ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_104⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_107 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false)]) 21
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (6, true), (7, false), (5, true), (4, false), (3, false), (4, false), (7, false)]) 5 true pcut_107.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_107 non_107 ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_106⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_108 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) 3 true pcut_108.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_108 non_108 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_105⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_107⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_109 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) 1 true pcut_109.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_109 non_109 ⟨trivial, ⟨⟨trivial, ok_100⟩, ⟨⟨ok_103, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_102⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩, ok_108⟩⟩⟩)
private lemma ok_110 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)]) 9 true pcut_110.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_110 non_110 ⟨⟨⟨ok_92, ⟨trivial, ok_91⟩⟩, ok_99⟩, ok_109⟩)
private lemma ok_118 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true), (2, true)]) 3 false pcut_118.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_118 non_118 ⟨trivial, ⟨ok_115, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_114⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_119 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false), (9, true)]) 2 true pcut_119.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_119 non_119 ⟨ok_118, ⟨trivial, ⟨ok_117, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_116⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_120 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, false)]) 9 false pcut_120.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_120 non_120 ⟨ok_112, ⟨ok_111, trivial⟩⟩)
private lemma ok_126 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)]) 12
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false), (2, true)]) 3 false pcut_126.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_126 non_126 ⟨trivial, ⟨ok_123, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_122⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_127 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, false)]) 2 true pcut_127.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_127 non_127 ⟨ok_126, ⟨trivial, ⟨ok_125, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_124⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩)
private lemma ok_132 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, false), (6, true)]) 7 true pcut_132.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_132 non_132 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_131, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_130⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_136 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true), (8, true)]) 7 false pcut_136.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_136 non_136 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_133⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_137 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true)]) 13
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true), (2, true), (3, true)]) 8 true pcut_137.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_137 non_137 ⟨ok_136, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_135, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_134, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩)
private lemma ok_138 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true), (9, true)]) 2 true pcut_138.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_138 non_138 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_129, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, ok_132⟩⟩, ⟨trivial, ok_137⟩⟩)
private lemma ok_139 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false), (1, true)]) 9 true pcut_139.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_139 non_139 ⟨⟨trivial, ok_128⟩, ok_138⟩)
private lemma ok_142 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, false)]) 9 true pcut_142.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_142 non_142 ⟨trivial, ok_141⟩)
private lemma ok_146 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true)]) 19
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (4, true), (8, true)]) 5 true pcut_146.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_146 non_146 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_144⟩, trivial⟩, ok_145⟩⟩⟩⟩⟩)
private lemma ok_147 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true)]) 14
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true), (9, true), (3, false), (6, true)]) 7 false pcut_147.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_147 non_147 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_146⟩⟩⟩⟩, trivial⟩)
private lemma ok_149 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false), (2, true)]) 9 false pcut_149.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_149 non_149 ⟨ok_143, trivial⟩)
private lemma ok_150 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)]) 2 false pcut_150.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_150 non_150 ⟨⟨trivial, ok_140⟩, ok_142⟩)
private lemma ok_153 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, false)]) 9 false pcut_153.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_153 non_153 ⟨trivial, ok_151⟩)
private lemma ok_156 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true), (2, true)]) 9 false pcut_156.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_156 non_156 ⟨ok_154, trivial⟩)
private lemma ok_157 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) 2 false pcut_157.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_157 non_157 ⟨ok_153, ⟨trivial, ok_152⟩⟩)
private lemma ok_158 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)]) 1 true pcut_158.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_158 non_158 ⟨ok_157, ⟨ok_156, ⟨ok_155, trivial⟩⟩⟩)
private lemma ok_159 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) 9 false pcut_159.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_159 non_159 ⟨⟨ok_120, ⟨⟨ok_113, trivial⟩, ok_119⟩⟩, ⟨⟨⟨ok_121, trivial⟩, ok_127⟩, ok_139⟩⟩)
private lemma ok_160 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 2 false pcut_160.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_160 non_160 ⟨⟨ok_90, ⟨trivial, ⟨ok_89, ⟨trivial, ok_88⟩⟩⟩⟩, ok_110⟩)
private lemma ok_163 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false), (1, false)]) 2 true pcut_163.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_163 non_163 ⟨trivial, ok_162⟩)
private lemma ok_165 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, false)]) 1 true pcut_165.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_165 non_165 ⟨trivial, ⟨ok_164, trivial⟩⟩)
private lemma ok_168 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)]) 11
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true), (1, false)]) 2 true pcut_168.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_168 non_168 ⟨trivial, ok_167⟩)
private lemma ok_170 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false), (9, true)]) 1 false pcut_170.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_170 non_170 ⟨⟨trivial, ok_166⟩, ok_168⟩)
private lemma ok_171 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9 false pcut_171.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_171 non_171 ⟨⟨⟨trivial, ok_161⟩, ok_163⟩, ok_165⟩)
private lemma ok_175 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)]) 2 true pcut_175.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_175 non_175 ⟨ok_174, trivial⟩)
private lemma ok_177 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true)]) 9 true pcut_177.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_177 non_177 ⟨⟨⟨⟨trivial, ok_172⟩, ok_173⟩, ok_175⟩, ⟨trivial, ⟨ok_176, trivial⟩⟩⟩)
private lemma ok_178 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 1 false pcut_178.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_178 non_178 ⟨ok_160, ⟨ok_159, ⟨⟨ok_150, ⟨ok_149, ⟨⟨trivial, ⟨ok_147, trivial⟩⟩, ok_148⟩⟩⟩, ok_158⟩⟩⟩)
private lemma ok_184 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, false), (9, true)]) 1 true pcut_184.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_184 non_184 ⟨trivial, ⟨ok_183, trivial⟩⟩)
private lemma ok_189 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, false), (1, true)]) 9 true pcut_189.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_189 non_189 ⟨trivial, ok_188⟩)
private lemma ok_192 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, false)]) 2 true pcut_192.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_192 non_192 ⟨trivial, ⟨ok_191, trivial⟩⟩)
private lemma ok_195 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true), (1, true)]) 2 true pcut_195.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_195 non_195 ⟨trivial, ok_194⟩)
private lemma ok_196 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true), (9, true)]) 1 false pcut_196.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_196 non_196 ⟨⟨trivial, ok_190⟩, ok_192⟩)
private lemma ok_197 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false), (2, true)]) 9 false pcut_197.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_197 non_197 ⟨⟨ok_186, ⟨trivial, ok_185⟩⟩, ⟨⟨trivial, ok_187⟩, ok_189⟩⟩)
private lemma ok_198 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, false)]) 2 false pcut_198.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_198 non_198 ⟨⟨⟨trivial, ok_179⟩, ok_180⟩, ⟨⟨ok_182, ⟨ok_181, trivial⟩⟩, ok_184⟩⟩)
private lemma ok_202 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false), (9, true)]) 1 false pcut_202.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_202 non_202 ⟨ok_201, trivial⟩)
private lemma ok_203 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, false)]) 9 false pcut_203.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_203 non_203 ⟨⟨trivial, ok_199⟩, ok_200⟩)
private lemma ok_206 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true), (9, true)]) 1 false pcut_206.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_206 non_206 ⟨⟨ok_204, trivial⟩, ⟨ok_205, trivial⟩⟩)
private lemma ok_207 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (1, true), (2, true)]) 9 false pcut_207.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_207 non_207 ⟨ok_203, ⟨ok_202, trivial⟩⟩)
private lemma ok_208 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 1 true pcut_208.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_208 non_208 ⟨trivial, ⟨ok_207, ⟨ok_206, trivial⟩⟩⟩)
private lemma ok_209 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, false)]) 0 true pcut_209.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_209 non_209 ⟨⟨ok_198, ⟨ok_197, ⟨ok_196, ⟨⟨ok_193, trivial⟩, ok_195⟩⟩⟩⟩, ok_208⟩)
private lemma ok_213 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, false)]) 9 true pcut_213.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_213 non_213 ⟨⟨trivial, ok_211⟩, ok_212⟩)
private lemma ok_216 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, false)]) 1 true pcut_216.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_216 non_216 ⟨ok_215, trivial⟩)
private lemma ok_219 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true), (9, true)]) 1 false pcut_219.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_219 non_219 ⟨trivial, ok_217⟩)
private lemma ok_220 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false), (2, true)]) 9 false pcut_220.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_220 non_220 ⟨⟨ok_214, trivial⟩, ok_216⟩)
private lemma ok_221 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, false)]) 2 true pcut_221.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_221 non_221 ⟨ok_220, ⟨ok_219, ⟨trivial, ok_218⟩⟩⟩)
private lemma ok_225 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false), (1, true), (2, true)]) 9 true pcut_225.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_225 non_225 ⟨⟨ok_224, trivial⟩, trivial⟩)
private lemma ok_226 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) 1 true pcut_226.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_226 non_226 ⟨trivial, ⟨⟨⟨ok_222, trivial⟩, ⟨ok_223, trivial⟩⟩, ok_225⟩⟩)
private lemma ok_231 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true), (1, false), (2, true)]) 9 false pcut_231.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_231 non_231 ⟨ok_229, ⟨ok_228, trivial⟩⟩)
private lemma ok_234 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true)]) 6
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, true)]) 1 false pcut_234.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_234 non_234 ⟨⟨trivial, ok_227⟩, ⟨ok_231, ⟨ok_230, trivial⟩⟩⟩)
private lemma ok_235 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true), (9, true)]) 0 true pcut_235.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_235 non_235 ⟨⟨⟨⟨⟨trivial, ok_210⟩, ok_213⟩, ok_221⟩, ok_226⟩, ⟨ok_234, ⟨trivial, ⟨⟨⟨ok_232, trivial⟩, ok_233⟩, trivial⟩⟩⟩⟩)
private lemma ok_236 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H55 T55) [(0, false), (1, true), (2, true)])
      (walkML (initML H55) [(0, false), (1, true), (2, true)])
      (walkML (initML T55) [(0, false), (1, true), (2, true)]) 9 false pcut_236.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_236 non_236 ⟨ok_85, ⟨trivial, ⟨ok_84, ⟨trivial, ⟨⟨ok_78, ⟨⟨ok_76, ⟨ok_75, trivial⟩⟩, ok_77⟩⟩, ⟨trivial, ok_83⟩⟩⟩⟩⟩⟩)
private lemma ok_237 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H55 T55) [(0, false)])
      (walkML (initML H55) [(0, false)])
      (walkML (initML T55) [(0, false)]) 1 false pcut_237.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_237 non_237 ⟨ok_49, ⟨trivial, ⟨trivial, ⟨trivial, ok_48⟩⟩⟩⟩)
private lemma ok_242 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H55 T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML H55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 8 false pcut_242.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_242 non_242 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_238⟩⟩⟩⟩, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, ok_239⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_241, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_240⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_243 :
    checkChild allOrds_55 faces_55 (walkB rootBox [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true)]) 10
      (walkP (mulMask 10 H55 T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true)])
      (walkML (initML H55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true)])
      (walkML (initML T55) [(0, true), (1, true), (2, true), (4, true), (8, true), (5, true), (9, false), (6, false), (7, false), (3, true)]) 4 false pcut_243.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_243 non_243 ⟨⟨⟨⟨⟨⟨trivial, ⟨ok_242, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_244 :
    checkChild allOrds_55 faces_55 (walkB rootBox []) 0
      (walkP (mulMask 10 H55 T55) [])
      (walkML (initML H55) [])
      (walkML (initML T55) []) 0 true pcut_244.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_244 non_244 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_243, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H55 T55 allOrds_55 faces_55 pcut_245.toTree = true :=
  checkSWAR_of_cut pcut_245 non_245 ⟨⟨ok_237, ⟨trivial, ⟨ok_236, ⟨⟨⟨ok_178, ⟨trivial, ⟨⟨ok_171, ⟨ok_170, ⟨trivial, ⟨ok_169, trivial⟩⟩⟩⟩, ok_177⟩⟩⟩, ok_209⟩, ok_235⟩⟩⟩⟩, ok_244⟩

theorem t55_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t55) : False := by
  apply swar_sub_impossible (symOrds := symOrds_55) (ord9Steps := ord9_55)
    (faces := faces_55) (tr := pcut_245.toTree) ht hr hn h11 hp
  · intro q
    rw [H55_eq, T55_eq]
    exact hdom_55 q
  · exact hord9_55
  · rw [H55_eq, T55_eq]
    exact hfaces_55
  · rw [H55_eq, T55_eq, allOrds_55_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR55
