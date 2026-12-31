import TenF3SWAR515Common
import TenF3SWAR515P0
import TenF3SWAR515P1
import TenF3SWAR515P2
import TenF3SWAR515P3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t515 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H515_eq : assemble ten t515.rows true = H515 := by decide
private lemma T515_eq : assemble ten t515.rows false = T515 := by decide

private lemma allOrds_515_eq :
    symOrds_515 ++ ord9_515.map (fun s => (s.u, s.l)) = allOrds_515 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_515 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H515) = Bundles.avg q (Bundles.ind ∘ read H515) ∧
      Bundles.avg q' (Bundles.ind ∘ read T515) = Bundles.avg q (Bundles.ind ∘ read T515) ∧
      ∀ s ∈ symOrds_515, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H515 T515 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_515, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_515 : ord9_515.all (checkOrd9 t515) = true := by decide

private lemma hfaces_515 : faces_515.all (checkFaceSub H515 T515) = true := by decide

private lemma ok_2 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true), (7, true), (2, true), (4, true), (6, true), (8, true), (9, true), (3, false), (4, true)]) 5 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_3 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true)]) 15
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (8, true), (9, true), (5, true)]) 7 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_2, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_4 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true), (3, false), (6, true), (7, false), (5, false)]) 3 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)]) 6
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T515) [(0, false), (1, false), (0, false), (1, true), (2, true), (9, true)]) 3 false pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨⟨⟨trivial, ok_4⟩, ok_5⟩, ok_6⟩⟩)
private lemma ok_10 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, false), (0, false)]) 3
      (walkP (mulMask 10 H515 T515) [(0, false), (1, false), (0, false)])
      (walkML (initML H515) [(0, false), (1, false), (0, false)])
      (walkML (initML T515) [(0, false), (1, false), (0, false)]) 1 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨ok_9, ⟨ok_8, ⟨trivial, ok_7⟩⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, false), (0, false)]) 9 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ok_14⟩)
private lemma ok_21 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true), (1, true), (2, true), (0, false), (9, true)]) 0 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨ok_19, ⟨ok_18, trivial⟩⟩)
private lemma ok_24 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 6
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false), (1, true), (2, true)]) 1 true pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨trivial, ⟨⟨ok_22, ⟨ok_21, ⟨trivial, ok_20⟩⟩⟩, ⟨trivial, ⟨ok_23, trivial⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, false)]) 4
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, false)]) 1 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨ok_13, ⟨ok_12, trivial⟩⟩, trivial⟩)
private lemma ok_27 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false)]) 17
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true), (1, false), (3, true), (5, false), (8, false), (4, true), (6, false)]) 2 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨ok_26, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_28 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true)]) 11
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true), (4, true), (5, false), (8, true)]) 1 false pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨ok_27, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_29 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, false), (7, true)]) 4 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨trivial, ⟨ok_28, trivial⟩⟩, trivial⟩)
private lemma ok_32 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true)]) 15
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false), (3, true), (2, true), (1, false), (8, true), (9, true), (5, true)]) 7 true pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_30, trivial⟩⟩, ok_31⟩⟩⟩⟩⟩⟩)
private lemma ok_33 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, false)]) 3 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_32⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_35 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false)]) 16
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, false), (8, true), (2, false), (1, false), (3, true), (4, false), (7, false)]) 8 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_34, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_38 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (6, true), (8, false)]) 1 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_37, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false)]) 16
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true), (9, false), (8, false), (3, false), (7, true), (1, false), (8, false)]) 4 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_38⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_40 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true), (4, true)]) 9 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨⟨trivial, ⟨⟨⟨ok_39, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_41 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false), (5, true)]) 4 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨ok_40, trivial⟩)
private lemma ok_42 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, false)]) 5 true pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨ok_35, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ok_36⟩⟩, ok_41⟩)
private lemma ok_48 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false), (1, false), (7, false), (8, false), (4, false), (0, false), (2, true), (3, false), (5, true), (8, false)]) 1 true pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ok_45⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_47, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_46⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_49 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false)]) 14
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true), (5, true), (6, true), (9, false), (3, false), (8, false)]) 1 false pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ok_44⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_48⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_51 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true), (7, true), (4, true)]) 5 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨⟨ok_43, trivial⟩, ⟨⟨⟨⟨ok_49, trivial⟩, trivial⟩, trivial⟩, ok_50⟩⟩)
private lemma ok_53 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (6, true)]) 7 true pcut_53.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_53 non_53 ⟨ok_52, ⟨trivial, ok_51⟩⟩)
private lemma ok_57 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false), (8, false), (3, false), (4, true), (5, false), (6, false), (0, false), (5, false), (7, true), (2, false), (6, false), (9, true)]) 1 true pcut_57.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_57 non_57 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_56⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_58 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false)]) 12
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false), (7, true), (4, true), (1, false), (5, false)]) 8 false pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_55, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_57⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_59 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false)]) 8
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, false)]) 7 true pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨⟨⟨ok_58, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_62 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true)]) 23
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true), (2, false), (1, false), (4, false), (8, false), (3, false), (0, false), (4, false), (4, false), (5, true), (6, true), (7, false), (7, false), (9, true)]) 1 true pcut_62.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_62 non_62 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_61⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_63 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true)]) 10
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true), (6, true), (7, false), (5, true)]) 2 false pcut_63.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_63 non_63 ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_60, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_62⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_64 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true)]) 7
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (8, true)]) 6 true pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨⟨trivial, ⟨ok_63, trivial⟩⟩, trivial⟩)
private lemma ok_65 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H515) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T515) [(0, false), (1, true), (2, true), (9, true), (0, false)]) 3 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨⟨trivial, ⟨trivial, ok_29⟩⟩, ⟨⟨⟨trivial, ok_33⟩, ok_42⟩, ok_53⟩⟩)
private lemma ok_67 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H515 T515) [(0, false), (1, true), (2, true)])
      (walkML (initML H515) [(0, false), (1, true), (2, true)])
      (walkML (initML T515) [(0, false), (1, true), (2, true)]) 9 false pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨ok_25, ⟨trivial, ⟨⟨⟨ok_16, ⟨ok_15, trivial⟩⟩, ok_17⟩, ok_24⟩⟩⟩)
private lemma ok_68 :
    checkChild allOrds_515 faces_515 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H515 T515) [(0, false)])
      (walkML (initML H515) [(0, false)])
      (walkML (initML T515) [(0, false)]) 1 false pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨⟨trivial, ok_10⟩, ok_11⟩)
private lemma ok_root :
    checkSWAR H515 T515 allOrds_515 faces_515 pcut_69.toTree = true :=
  checkSWAR_of_cut pcut_69 non_69 ⟨⟨ok_68, ⟨trivial, ⟨ok_67, ⟨⟨ok_65, ⟨⟨ok_54, trivial⟩, ⟨⟨trivial, ok_59⟩, ok_64⟩⟩⟩, ok_66⟩⟩⟩⟩, trivial⟩

theorem t515_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t515) : False := by
  apply swar_sub_impossible (symOrds := symOrds_515) (ord9Steps := ord9_515)
    (faces := faces_515) (tr := pcut_69.toTree) ht hr hn h11 hp
  · intro q
    rw [H515_eq, T515_eq]
    exact hdom_515 q
  · exact hord9_515
  · rw [H515_eq, T515_eq]
    exact hfaces_515
  · rw [H515_eq, T515_eq, allOrds_515_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR515
