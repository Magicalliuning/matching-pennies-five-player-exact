import TenF3SWAR9176Common
import TenF3SWAR9176P0
import TenF3SWAR9176P1
import TenF3SWAR9176P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9176 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H9176_eq : assemble ten t9176.rows true = H9176 := by decide
private lemma T9176_eq : assemble ten t9176.rows false = T9176 := by decide

private lemma allOrds_9176_eq :
    symOrds_9176 ++ ord9_9176.map (fun s => (s.u, s.l)) = allOrds_9176 := rfl

private def σ06 : Fin 10 → Fin 10 := ![6, 1, 8, 3, 9, 5, 0, 7, 2, 4]
private lemma hdom_9176 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9176) = Bundles.avg q (Bundles.ind ∘ read H9176) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9176) = Bundles.avg q (Bundles.ind ∘ read T9176) ∧
      ∀ s ∈ symOrds_9176, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9176 T9176 σ06 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 0) (b := 6) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9176, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_9176 : ord9_9176.all (checkOrd9 t9176) = true := by decide

private lemma hfaces_9176 : faces_9176.all (checkFaceSub H9176 T9176) = true := by decide

private lemma ok_1 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true)]) 11
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true), (4, false), (8, false), (4, true), (5, false), (1, true), (3, true), (6, true)]) 5 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_3 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, false), (0, true), (1, true), (6, true)]) 4
      (walkP (mulMask 10 H9176 T9176) [(0, false), (0, true), (1, true), (6, true)])
      (walkML (initML H9176) [(0, false), (0, true), (1, true), (6, true)])
      (walkML (initML T9176) [(0, false), (0, true), (1, true), (6, true)]) 4 false pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩, trivial⟩⟩, trivial⟩)
private lemma ok_4 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H9176 T9176) [(0, false)])
      (walkML (initML H9176) [(0, false)])
      (walkML (initML T9176) [(0, false)]) 0 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨ok_3, ⟨trivial, ok_2⟩⟩⟩⟩)
private lemma ok_7 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)]) 34
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, false), (7, true), (4, true), (3, false), (3, false), (1, false), (3, false), (4, true), (7, true), (9, true), (9, true), (0, true), (3, false), (4, true), (7, true), (1, true), (0, false), (1, false), (6, false), (4, true), (5, true), (7, true), (9, true)]) 2 false pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨⟨ok_6, trivial⟩, trivial⟩)
private lemma ok_11 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true)]) 24
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true), (8, true), (4, true), (3, false), (3, false), (4, true), (7, true), (7, true), (9, true), (1, false), (2, false), (3, false), (4, true), (9, true)]) 0 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_10⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_12 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true)]) 11
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false), (6, true), (5, true), (5, true)]) 8 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_9, ⟨⟨trivial, ⟨trivial, ⟨ok_8, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)]) 8
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, false), (6, false), (0, false)]) 6 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨trivial, ⟨ok_12, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_11⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_18 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)]) 25
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false), (3, false), (4, true), (4, true), (7, true), (7, true), (9, true), (9, true), (0, true), (6, true)]) 2 false pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_15, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, ok_16⟩, ok_17⟩)
private lemma ok_19 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)]) 16
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, false), (5, false), (0, false), (6, false)]) 3 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_18, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_21 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true), (5, false), (9, true), (6, true), (2, false), (2, false)]) 8 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_20, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_24 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)]) 22
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, false), (4, true)]) 5 false pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_21, trivial⟩, ok_22⟩, ok_23⟩⟩⟩)
private lemma ok_28 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)]) 27
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false), (6, false), (3, false), (4, true), (9, true), (7, true), (0, true), (6, true), (4, true), (5, false), (9, true), (2, false), (2, false)]) 8 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_27, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)]) 15
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false), (1, false), (3, false), (1, true), (7, true), (0, false)]) 6 false pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨ok_24, trivial⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_25⟩, ok_26⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ok_28⟩, ok_29⟩, ok_30⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_32 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)]) 10
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true), (4, true), (5, false)]) 1 false pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨⟨⟨⟨⟨⟨ok_19, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨⟨ok_31, trivial⟩, trivial⟩⟩⟩, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)]) 8
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true), (5, true), (3, false), (7, true)]) 4 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨⟨ok_32, trivial⟩, trivial⟩)
private lemma ok_35 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, false), (9, true)]) 5 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨⟨trivial, ok_13⟩, trivial⟩, ok_14⟩)
private lemma ok_38 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true)]) 11
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, false), (6, true), (4, true)]) 8 true pcut_38.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_38 non_38 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_36⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨ok_37, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_40 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false)]) 20
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false), (7, true), (0, false), (1, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false)]) 9 true pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_39⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_41 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false)]) 10
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, false), (8, false), (5, true), (4, true), (3, false)]) 7 true pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ok_40⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_46 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) 21
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false), (4, true), (7, true), (8, false), (9, true)]) 0 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨ok_43, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_47 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false)]) 17
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true), (0, false), (5, false), (1, false), (3, false), (3, false), (9, true), (6, false), (3, false)]) 4 true pcut_47.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_47 non_47 ⟨trivial, ⟨⟨trivial, ⟨ok_46, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨ok_45, ⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨ok_44, trivial⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_48 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true)]) 9
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true), (5, true), (8, false), (7, true), (4, true)]) 0 false pcut_48.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_48 non_48 ⟨⟨⟨⟨⟨trivial, ⟨⟨⟨trivial, ok_47⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_49 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true), (2, true), (9, true)]) 5
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true), (2, true), (9, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true), (2, true), (9, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true), (2, true), (9, true)]) 5 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨trivial, ⟨trivial, ⟨ok_48, trivial⟩⟩⟩, trivial⟩)
private lemma ok_50 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true), (1, true)]) 3
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true), (1, true)])
      (walkML (initML H9176) [(0, true), (6, true), (1, true)])
      (walkML (initML T9176) [(0, true), (6, true), (1, true)]) 2 false pcut_50.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_50 non_50 ⟨⟨ok_5, trivial⟩, ⟨ok_35, ⟨⟨ok_34, ⟨trivial, ok_33⟩⟩, trivial⟩⟩⟩)
private lemma ok_51 :
    checkChild allOrds_9176 faces_9176 (walkB rootBox [(0, true), (6, true)]) 2
      (walkP (mulMask 10 H9176 T9176) [(0, true), (6, true)])
      (walkML (initML H9176) [(0, true), (6, true)])
      (walkML (initML T9176) [(0, true), (6, true)]) 1 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨ok_50, ⟨trivial, ⟨⟨⟨ok_42, ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_38⟩⟩⟩, ⟨⟨trivial, ok_41⟩, trivial⟩⟩⟩, trivial⟩, ok_49⟩⟩⟩)
private lemma ok_root :
    checkSWAR H9176 T9176 allOrds_9176 faces_9176 pcut_52.toTree = true :=
  checkSWAR_of_cut pcut_52 non_52 ⟨⟨trivial, ok_4⟩, ⟨trivial, ⟨trivial, ok_51⟩⟩⟩

theorem t9176_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9176) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9176) (ord9Steps := ord9_9176)
    (faces := faces_9176) (tr := pcut_52.toTree) ht hr hn h11 hp
  · intro q
    rw [H9176_eq, T9176_eq]
    exact hdom_9176 q
  · exact hord9_9176
  · rw [H9176_eq, T9176_eq]
    exact hfaces_9176
  · rw [H9176_eq, T9176_eq, allOrds_9176_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9176
