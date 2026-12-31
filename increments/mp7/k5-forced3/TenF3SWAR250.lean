import TenF3SWAR250Common
import TenF3SWAR250P0
import TenF3SWAR250P1
import TenF3SWAR250P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t250 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H250_eq : assemble ten t250.rows true = H250 := by decide
private lemma T250_eq : assemble ten t250.rows false = T250 := by decide

private lemma allOrds_250_eq :
    symOrds_250 ++ ord9_250.map (fun s => (s.u, s.l)) = allOrds_250 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_250 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H250) = Bundles.avg q (Bundles.ind ∘ read H250) ∧
      Bundles.avg q' (Bundles.ind ∘ read T250) = Bundles.avg q (Bundles.ind ∘ read T250) ∧
      ∀ s ∈ symOrds_250, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H250 T250 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_250, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_250 : ord9_250.all (checkOrd9 t250) = true := by decide

private lemma hfaces_250 : faces_250.all (checkFaceSub H250 T250) = true := by decide

private lemma ok_4 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, false)]) 2 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨ok_3, trivial⟩⟩)
private lemma ok_9 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false)]) 16
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true), (3, true), (8, true), (8, false), (3, false)]) 4 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_8, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_10 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) 12
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true), (9, true)]) 3 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨ok_7, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, ok_9⟩, trivial⟩, trivial⟩⟩)
private lemma ok_11 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true)]) 11
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true), (1, true), (2, true)]) 9 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨ok_5, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩⟩, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_6, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩, ok_10⟩)
private lemma ok_12 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false), (9, true)]) 1 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ok_4⟩)
private lemma ok_13 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, false)]) 9 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨ok_12, ⟨trivial, ⟨trivial, ok_11⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, false)]) 1 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ok_15⟩)
private lemma ok_19 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, false)]) 2 true pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ok_18⟩)
private lemma ok_22 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true), (1, true)]) 2 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨ok_21, trivial⟩)
private lemma ok_23 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true), (9, true)]) 1 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨⟨ok_20, trivial⟩, ok_22⟩)
private lemma ok_24 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false), (2, true)]) 9 false pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨⟨trivial, ok_14⟩, ok_16⟩)
private lemma ok_25 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 7
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, false)]) 2 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨ok_24, ⟨⟨⟨ok_17, trivial⟩, ok_19⟩, ok_23⟩⟩)
private lemma ok_28 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, false)]) 9 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨ok_27, trivial⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)]) 10
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false), (1, true), (2, true), (9, true), (1, false)]) 2 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨ok_29, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 6
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, false)]) 1 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨trivial, ⟨⟨⟨ok_26, trivial⟩, ok_28⟩, ⟨⟨ok_31, ⟨ok_30, trivial⟩⟩, ok_32⟩⟩⟩)
private lemma ok_36 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false)]) 7
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, false)]) 1 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨⟨⟨trivial, ok_34⟩, trivial⟩, ok_35⟩)
private lemma ok_41 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)]) 9
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false), (2, true)]) 1 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨trivial, ⟨trivial, ok_39⟩⟩)
private lemma ok_42 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false)]) 8
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true), (9, true), (1, false)]) 2 true pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨ok_41, ⟨trivial, ok_40⟩⟩)
private lemma ok_45 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 6
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, false), (0, true)]) 9 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨⟨⟨⟨trivial, ok_37⟩, ok_38⟩, ok_42⟩, ⟨trivial, ⟨⟨ok_43, trivial⟩, ok_44⟩⟩⟩)
private lemma ok_48 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) 6
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true), (0, false)]) 9 true pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨⟨⟨ok_46, trivial⟩, ok_47⟩, trivial⟩)
private lemma ok_49 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, true)]) 5
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true), (0, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true), (0, true)]) 0 false pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨trivial, ok_48⟩)
private lemma ok_50 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H250 T250) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H250) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T250) [(0, false), (1, true), (2, true), (9, true)]) 0 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨⟨⟨⟨⟨⟨trivial, ok_1⟩, ok_2⟩, ok_13⟩, ok_25⟩, ok_33⟩, ⟨⟨ok_36, trivial⟩, ok_45⟩⟩)
private lemma ok_51 :
    checkChild allOrds_250 faces_250 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H250 T250) [(0, false)])
      (walkML (initML H250) [(0, false)])
      (walkML (initML T250) [(0, false)]) 1 false pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨⟨trivial, ⟨ok_0, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H250 T250 allOrds_250 faces_250 pcut_52.toTree = true :=
  checkSWAR_of_cut pcut_52 non_52 ⟨⟨ok_51, ⟨trivial, ⟨trivial, ⟨ok_50, ⟨ok_49, trivial⟩⟩⟩⟩⟩, trivial⟩

theorem t250_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t250) : False := by
  apply swar_sub_impossible (symOrds := symOrds_250) (ord9Steps := ord9_250)
    (faces := faces_250) (tr := pcut_52.toTree) ht hr hn h11 hp
  · intro q
    rw [H250_eq, T250_eq]
    exact hdom_250 q
  · exact hord9_250
  · rw [H250_eq, T250_eq]
    exact hfaces_250
  · rw [H250_eq, T250_eq, allOrds_250_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR250
