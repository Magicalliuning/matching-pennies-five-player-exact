import TenF3SWAR9471Common
import TenF3SWAR9471P0
import TenF3SWAR9471P1
import TenF3SWAR9471P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9471 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H9471_eq : assemble ten t9471.rows true = H9471 := by decide
private lemma T9471_eq : assemble ten t9471.rows false = T9471 := by decide

private lemma allOrds_9471_eq :
    symOrds_9471 ++ ord9_9471.map (fun s => (s.u, s.l)) = allOrds_9471 := rfl

private def σ06 : Fin 10 → Fin 10 := ![6, 1, 8, 3, 9, 5, 0, 7, 2, 4]
private lemma hdom_9471 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9471) = Bundles.avg q (Bundles.ind ∘ read H9471) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9471) = Bundles.avg q (Bundles.ind ∘ read T9471) ∧
      ∀ s ∈ symOrds_9471, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9471 T9471 σ06 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 0) (b := 6) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9471, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_9471 : ord9_9471.all (checkOrd9 t9471) = true := by decide

private lemma hfaces_9471 : faces_9471.all (checkFaceSub H9471 T9471) = true := by decide

private lemma ok_3 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)]) 24
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)]) 4 false pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩⟩⟩, ok_1⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_4 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true)]) 16
      (walkP (mulMask 10 H9471 T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true)])
      (walkML (initML H9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true)])
      (walkML (initML T9471) [(0, false), (4, false), (8, false), (5, false), (7, false), (3, true), (1, true), (9, false), (2, true), (6, true), (4, true), (0, true), (1, true), (2, true), (3, true), (6, true)]) 5 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_3, ⟨trivial, ⟨⟨⟨ok_2, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_8 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, false), (2, false), (2, false), (8, true), (8, true), (8, true), (9, true), (9, true), (9, true)]) 4 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_11 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, false), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 9 false pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_9⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_14 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 37
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false), (9, true), (0, true), (1, true), (2, true), (3, true), (5, true), (7, true), (4, true), (6, true), (8, false)]) 9 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_12⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_15 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false), (2, true), (2, true), (2, true), (4, true), (4, true), (4, true), (8, false), (8, false), (8, false)]) 9 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_11, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_10⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)]) 18
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, false)]) 2 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_6, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, ok_8⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_19 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true)]) 18
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true), (5, true)]) 2 true pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_18⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true)]) 17
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, false), (7, false), (1, true)]) 5 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨ok_16, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_15, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_14, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_13⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false)]) 17
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true), (3, true), (1, true), (5, false)]) 7 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_21⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ok_22⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_23⟩⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_24, trivial⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_27 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true)]) 14
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (1, true), (3, true), (5, true), (7, true), (0, true), (0, true), (6, true), (6, true)]) 3 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨trivial, ⟨ok_20, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_17, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ok_19⟩⟩⟩, trivial⟩)
private lemma ok_30 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true)]) 26
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true), (9, true), (3, false), (7, false), (1, false), (2, false), (8, true)]) 5 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨trivial, ok_29⟩)
private lemma ok_32 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true)]) 20
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false), (3, true), (5, false), (8, true), (0, true), (1, false), (6, true), (5, true), (9, true), (7, true), (0, true), (2, false), (6, true), (8, true)]) 9 true pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨⟨⟨⟨trivial, ⟨ok_30, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, ⟨⟨⟨⟨trivial, ⟨ok_31, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_33 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false)]) 7
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, false), (9, true), (3, false), (7, false)]) 3 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_32⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_36 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)]) 24
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false), (8, true), (1, true), (2, true), (3, true), (6, true), (7, false)]) 4 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_35, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_37 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false)]) 18
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false), (4, true), (0, false), (1, true), (2, true), (3, true), (6, true), (5, true), (9, false)]) 8 true pcut_37.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_37 non_37 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_36, trivial⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_38 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false)]) 10
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false), (7, false), (3, true), (5, false), (9, false)]) 4 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_37⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_39 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false)]) 6
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, false)]) 7 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨trivial, ⟨⟨⟨trivial, ok_38⟩, trivial⟩, trivial⟩⟩)
private lemma ok_42 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false)]) 27
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, false), (7, false), (1, false), (2, true), (8, false), (5, false)]) 9 false pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_40, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_45 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true)]) 26
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false), (3, true), (8, false), (5, false), (1, false), (2, true)]) 7 false pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨trivial, ok_44⟩)
private lemma ok_46 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false)]) 21
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true), (5, true), (4, true), (7, true), (0, true), (2, true), (4, true), (6, true), (8, false)]) 3 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨⟨trivial, ⟨⟨⟨ok_42, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_41, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, ok_43⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_47 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true)]) 13
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false), (4, true), (3, false), (7, false), (5, false), (3, true), (0, true), (1, false), (6, true)]) 5 true pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_46, ⟨⟨⟨⟨trivial, ⟨ok_45, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_48 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (8, false)]) 5
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true), (2, true), (8, false)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true), (2, true), (8, false)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true), (2, true), (8, false)]) 4 true pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_47⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_49 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true), (1, true)]) 3
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true), (1, true)])
      (walkML (initML H9471) [(0, true), (6, true), (1, true)])
      (walkML (initML T9471) [(0, true), (6, true), (1, true)]) 2 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨⟨ok_39, trivial⟩, ok_48⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox [(0, true), (6, true)]) 2
      (walkP (mulMask 10 H9471 T9471) [(0, true), (6, true)])
      (walkML (initML H9471) [(0, true), (6, true)])
      (walkML (initML T9471) [(0, true), (6, true)]) 1 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_28, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_27, ⟨trivial, ⟨⟨ok_25, trivial⟩, ok_26⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_51 :
    checkChild allOrds_9471 faces_9471 (walkB rootBox []) 0
      (walkP (mulMask 10 H9471 T9471) [])
      (walkML (initML H9471) [])
      (walkML (initML T9471) []) 0 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨trivial, ⟨ok_50, ⟨⟨ok_34, ⟨⟨⟨trivial, ok_33⟩, trivial⟩, trivial⟩⟩, ok_49⟩⟩⟩)
private lemma ok_root :
    checkSWAR H9471 T9471 allOrds_9471 faces_9471 pcut_52.toTree = true :=
  checkSWAR_of_cut pcut_52 non_52 ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_5, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_51⟩

theorem t9471_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9471) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9471) (ord9Steps := ord9_9471)
    (faces := faces_9471) (tr := pcut_52.toTree) ht hr hn h11 hp
  · intro q
    rw [H9471_eq, T9471_eq]
    exact hdom_9471 q
  · exact hord9_9471
  · rw [H9471_eq, T9471_eq]
    exact hfaces_9471
  · rw [H9471_eq, T9471_eq, allOrds_9471_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9471
