import TenF3SWAR9171Common
import TenF3SWAR9171P0
import TenF3SWAR9171P1
import TenF3SWAR9171P2
import TenF3SWAR9171P3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9171 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H9171_eq : assemble ten t9171.rows true = H9171 := by decide
private lemma T9171_eq : assemble ten t9171.rows false = T9171 := by decide

private lemma allOrds_9171_eq :
    symOrds_9171 ++ ord9_9171.map (fun s => (s.u, s.l)) = allOrds_9171 := rfl

private def σ06 : Fin 10 → Fin 10 := ![6, 1, 8, 3, 9, 5, 0, 7, 2, 4]
private lemma hdom_9171 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9171) = Bundles.avg q (Bundles.ind ∘ read H9171) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9171) = Bundles.avg q (Bundles.ind ∘ read T9171) ∧
      ∀ s ∈ symOrds_9171, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9171 T9171 σ06 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 0) (b := 6) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9171, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_9171 : ord9_9171.all (checkOrd9 t9171) = true := by decide

private lemma hfaces_9171 : faces_9171.all (checkFaceSub H9171 T9171) = true := by decide

private lemma ok_1 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true)]) 12
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false), (4, true), (1, true), (3, true), (6, true), (5, true)]) 8 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_0, trivial⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_2 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (5, false)]) 4 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩⟩)
private lemma ok_3 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true), (4, false)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true), (4, false)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true), (4, false)]) 8 false pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨⟨trivial, ok_2⟩, trivial⟩)
private lemma ok_5 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false), (0, true), (1, true), (6, true)]) 4
      (walkP (mulMask 10 H9171 T9171) [(0, false), (0, true), (1, true), (6, true)])
      (walkML (initML H9171) [(0, false), (0, true), (1, true), (6, true)])
      (walkML (initML T9171) [(0, false), (0, true), (1, true), (6, true)]) 4 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨ok_4, trivial⟩)
private lemma ok_6 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9171 T9171) [(0, false)])
      (walkML (initML H9171) [(0, false)])
      (walkML (initML T9171) [(0, false)]) 0 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨⟨ok_3, trivial⟩, ok_5⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true)]) 12
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, false), (3, false), (5, false), (7, false), (3, true), (0, true), (1, true), (4, true), (6, true), (9, true)]) 5 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, false), (3, false), (5, false)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, false), (3, false), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, false), (3, false), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, false), (3, false), (5, false)]) 7 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_8⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_12 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)]) 34
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, false), (7, true), (4, true), (3, false), (3, false), (5, true), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (5, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)]) 2 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨⟨ok_11, trivial⟩, trivial⟩)
private lemma ok_16 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true)]) 23
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (8, true), (1, false), (3, false), (3, false), (4, true), (4, true), (4, true), (5, true), (2, false), (3, false), (7, true), (7, true), (9, true), (9, true)]) 0 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_15⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_17 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)]) 9
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true)]) 8 false pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_14, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_13, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_12, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_20 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false)]) 6 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨ok_18, ⟨ok_17, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_16⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_25 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)]) 25
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)]) 2 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_22, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, ok_23⟩, ok_24⟩)
private lemma ok_26 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)]) 16
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)]) 3 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_25, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_28 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)]) 8 false pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_27, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_31 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)]) 22
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)]) 5 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_28, trivial⟩, ok_29⟩, ok_30⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)]) 8 true pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_34, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_38 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)]) 15
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)]) 6 false pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_31, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_32⟩, ok_33⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_35⟩, ok_36⟩, ok_37⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_39 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)]) 10
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)]) 1 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨⟨⟨⟨⟨⟨ok_26, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨⟨ok_38, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_40 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)]) 8
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)]) 4 true pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨ok_39, trivial⟩, trivial⟩)
private lemma ok_42 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false), (9, true)]) 5 false pcut_42.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_42 non_42 ⟨ok_20, ⟨ok_19, trivial⟩⟩)
private lemma ok_43 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, false)]) 4
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, false)]) 9 false pcut_43.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_43 non_43 ⟨trivial, ok_10⟩)
private lemma ok_45 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false)]) 20
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false), (4, true), (3, false), (7, true), (3, false), (5, true), (7, true), (8, false), (9, true), (9, true), (1, false), (3, false), (4, true), (8, false)]) 9 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_44⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_46 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, false)]) 4 true pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ok_45⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) 21
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) 0 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨ok_47, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_51 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false)]) 17
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false), (5, true), (8, false), (4, true), (3, false), (7, true), (5, false), (3, false), (9, true), (9, true), (1, false), (3, false)]) 4 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨trivial, ⟨⟨trivial, ⟨ok_50, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨ok_49, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨ok_48, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_52 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, false), (0, false)]) 5 true pcut_52.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_52 non_52 ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_51⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_58 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true)]) 13
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true)]) 5 true pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_56, trivial⟩, ok_57⟩⟩⟩⟩⟩⟩)
private lemma ok_59 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)]) 10
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)]) 5 false pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨trivial, ⟨trivial, ⟨trivial, ok_58⟩⟩⟩)
private lemma ok_60 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, false)]) 1 true pcut_60.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_60 non_60 ⟨⟨⟨ok_59, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_63 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true)]) 14
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false), (5, false), (3, true), (9, true), (1, false), (4, true)]) 5 true pcut_63.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_63 non_63 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_61, trivial⟩, ok_62⟩⟩⟩⟩⟩⟩)
private lemma ok_64 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false)]) 9
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true), (3, false), (7, false)]) 5 false pcut_64.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_64 non_64 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_63⟩⟩, trivial⟩⟩⟩)
private lemma ok_65 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)]) 7
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true), (0, true)]) 3 false pcut_65.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_65 non_65 ⟨⟨ok_64, trivial⟩, trivial⟩)
private lemma ok_66 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true)]) 6
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true), (6, true), (6, true)]) 0 true pcut_66.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_66 non_66 ⟨ok_65, trivial⟩)
private lemma ok_67 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true), (1, true), (2, true)]) 4
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true), (1, true), (2, true)])
      (walkML (initML H9171) [(0, true), (6, true), (1, true), (2, true)])
      (walkML (initML T9171) [(0, true), (6, true), (1, true), (2, true)]) 6 true pcut_67.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_67 non_67 ⟨⟨⟨⟨ok_53, trivial⟩, ok_54⟩, ok_55⟩, ⟨⟨trivial, ok_60⟩, ok_66⟩⟩)
private lemma ok_68 :
    checkChild allOrds_9171 faces_9171 (walkB rootBox [(0, true), (6, true)]) 2
      (walkP (mulMask 10 H9171 T9171) [(0, true), (6, true)])
      (walkML (initML H9171) [(0, true), (6, true)])
      (walkML (initML T9171) [(0, true), (6, true)]) 1 true pcut_68.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_68 non_68 ⟨⟨ok_43, ⟨ok_42, ⟨⟨⟨ok_21, trivial⟩, ⟨trivial, ok_40⟩⟩, ok_41⟩⟩⟩, ⟨⟨⟨⟨trivial, ok_46⟩, ok_52⟩, trivial⟩, ok_67⟩⟩)
private lemma ok_root :
    checkSWAR H9171 T9171 allOrds_9171 faces_9171 pcut_69.toTree = true :=
  checkSWAR_of_cut pcut_69 non_69 ⟨⟨trivial, ok_6⟩, ⟨trivial, ⟨⟨⟨⟨ok_9, trivial⟩, trivial⟩, trivial⟩, ok_68⟩⟩⟩

theorem t9171_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9171) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9171) (ord9Steps := ord9_9171)
    (faces := faces_9171) (tr := pcut_69.toTree) ht hr hn h11 hp
  · intro q
    rw [H9171_eq, T9171_eq]
    exact hdom_9171 q
  · exact hord9_9171
  · rw [H9171_eq, T9171_eq]
    exact hfaces_9171
  · rw [H9171_eq, T9171_eq, allOrds_9171_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9171
