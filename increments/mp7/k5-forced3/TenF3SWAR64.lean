import TenF3SWAR64Common
import TenF3SWAR64P0
import TenF3SWAR64P1
import TenF3SWAR64P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t64 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H64_eq : assemble ten t64.rows true = H64 := by decide
private lemma T64_eq : assemble ten t64.rows false = T64 := by decide

private lemma allOrds_64_eq :
    symOrds_64 ++ ord9_64.map (fun s => (s.u, s.l)) = allOrds_64 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_64 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H64) = Bundles.avg q (Bundles.ind ∘ read H64) ∧
      Bundles.avg q' (Bundles.ind ∘ read T64) = Bundles.avg q (Bundles.ind ∘ read T64) ∧
      ∀ s ∈ symOrds_64, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H64 T64 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_64, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_64 : ord9_64.all (checkOrd9 t64) = true := by decide

private lemma hfaces_64 : faces_64.all (checkFaceSub H64 T64) = true := by decide

private lemma ok_2 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true)]) 22
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true), (7, true), (0, false), (2, true), (4, true), (6, true), (8, true), (9, true)]) 3 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, ⟨ok_1, trivial⟩⟩)
private lemma ok_3 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true)]) 15
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true), (3, true), (1, true), (2, true), (4, true), (6, true), (8, true), (9, true), (5, true)]) 7 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_2, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_4 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)]) 7
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)])
      (walkML (initML H64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)])
      (walkML (initML T64) [(0, false), (1, false), (7, false), (3, false), (5, false), (2, true), (9, true)]) 3 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_6 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, false), (7, false)]) 3
      (walkP (mulMask 10 H64 T64) [(0, false), (1, false), (7, false)])
      (walkML (initML H64) [(0, false), (1, false), (7, false)])
      (walkML (initML T64) [(0, false), (1, false), (7, false)]) 3 false pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩, trivial⟩)
private lemma ok_8 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 23
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true), (8, false), (1, true), (2, true), (6, false), (7, false), (9, false)]) 4 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true), (4, false), (0, true), (6, false), (7, false), (9, false), (5, false), (3, true)]) 8 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_8⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true)]) 10
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true), (4, true), (5, true), (3, true)]) 4 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨ok_9, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_11 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true)]) 7
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, false), (6, false), (7, false), (8, true)]) 4 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨trivial, ⟨ok_10, trivial⟩⟩⟩)
private lemma ok_14 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true)]) 15
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false), (5, false), (8, true), (3, true), (1, false), (2, true), (9, true)]) 5 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_12, trivial⟩, ok_13⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_15 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false)]) 9
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, false), (4, true), (6, true), (7, false)]) 5 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_14⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_18 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false)]) 23
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true), (9, false), (0, false), (2, true), (3, true), (5, false), (6, false)]) 1 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_17⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_19 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true)]) 17
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false), (1, false), (5, false), (7, true), (4, false), (6, false), (8, true)]) 9 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_18⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_20 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false)]) 11
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, false), (8, true), (4, true), (5, false)]) 1 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_19, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_26 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false)]) 23
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false), (4, false), (5, false), (8, true), (6, false), (0, false), (2, true), (9, false), (3, true), (5, false), (6, false)]) 1 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_23⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨ok_25, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_24, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩)
private lemma ok_27 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false)]) 13
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false), (7, true), (8, true), (4, true), (1, false), (7, false), (5, false)]) 4 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_22⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, ok_26⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_29 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false)]) 7
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false), (3, true), (6, false)]) 7 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_27, trivial⟩, trivial⟩, trivial⟩, ok_28⟩⟩⟩)
private lemma ok_31 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true), (0, false)]) 5
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true), (0, false)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true), (0, false)]) 3 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨ok_16, ⟨trivial, ⟨⟨ok_15, trivial⟩, trivial⟩⟩⟩)
private lemma ok_32 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true), (9, true)]) 4
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true), (9, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true), (9, true)]) 0 false pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨ok_31, ⟨⟨⟨trivial, ⟨ok_21, ⟨⟨ok_20, trivial⟩, trivial⟩⟩⟩, ok_29⟩, ⟨trivial, ⟨ok_30, trivial⟩⟩⟩⟩)
private lemma ok_33 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false), (1, true), (2, true)]) 3
      (walkP (mulMask 10 H64 T64) [(0, false), (1, true), (2, true)])
      (walkML (initML H64) [(0, false), (1, true), (2, true)])
      (walkML (initML T64) [(0, false), (1, true), (2, true)]) 9 false pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨⟨trivial, ⟨trivial, ok_11⟩⟩, trivial⟩, trivial⟩)
private lemma ok_34 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H64 T64) [(0, false)])
      (walkML (initML H64) [(0, false)])
      (walkML (initML T64) [(0, false)]) 1 true pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨trivial, ⟨ok_33, ⟨ok_32, trivial⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false), (4, false), (0, false), (6, false), (7, false), (9, false), (5, false), (3, true)]) 8 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_35⟩⟩⟩⟩, trivial⟩, ⟨trivial, ⟨⟨⟨trivial, ok_36⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_38, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_37⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_40 :
    checkChild allOrds_64 faces_64 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)]) 10
      (walkP (mulMask 10 H64 T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML H64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)])
      (walkML (initML T64) [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (8, true), (6, false), (7, false), (9, false)]) 4 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨⟨⟨⟨⟨trivial, ⟨ok_39, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_41 :
    checkChild allOrds_64 faces_64 (walkB rootBox []) 0
      (walkP (mulMask 10 H64 T64) [])
      (walkML (initML H64) [])
      (walkML (initML T64) []) 0 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_40, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H64 T64 allOrds_64 faces_64 pcut_42.toTree = true :=
  checkSWAR_of_cut pcut_42 non_42 ⟨⟨⟨⟨ok_6, ⟨ok_5, trivial⟩⟩, trivial⟩, ok_34⟩, ok_41⟩

theorem t64_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t64) : False := by
  apply swar_sub_impossible (symOrds := symOrds_64) (ord9Steps := ord9_64)
    (faces := faces_64) (tr := pcut_42.toTree) ht hr hn h11 hp
  · intro q
    rw [H64_eq, T64_eq]
    exact hdom_64 q
  · exact hord9_64
  · rw [H64_eq, T64_eq]
    exact hfaces_64
  · rw [H64_eq, T64_eq, allOrds_64_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR64
