import TenF3SWAR3855Common
import TenF3SWAR3855P0
import TenF3SWAR3855P1
import TenF3SWAR3855P2
import TenF3SWAR3855P3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3855 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3855_eq : assemble ten t3855.rows true = H3855 := by decide
private lemma T3855_eq : assemble ten t3855.rows false = T3855 := by decide

private lemma allOrds_3855_eq :
    symOrds_3855 ++ ord9_3855.map (fun s => (s.u, s.l)) = allOrds_3855 := rfl

private def σ13 : Fin 10 → Fin 10 := ![0, 3, 7, 1, 4, 8, 9, 2, 5, 6]
private lemma hdom_3855 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3855) = Bundles.avg q (Bundles.ind ∘ read H3855) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3855) = Bundles.avg q (Bundles.ind ∘ read T3855) ∧
      ∀ s ∈ symOrds_3855, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H3855 T3855 σ13 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 3) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_3855, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_3855 : ord9_3855.all (checkOrd9 t3855) = true := by decide

private lemma hfaces_3855 : faces_3855.all (checkFaceSub H3855 T3855) = true := by decide

private lemma ok_3 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, false), (1, true), (3, true), (1, true), (3, true)]) 2 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ok_2⟩⟩)
private lemma ok_7 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, false), (3, true)]) 2 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ok_6⟩⟩)
private lemma ok_9 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true)]) 19
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false), (5, false), (4, true), (7, true), (9, true)]) 5 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_8, trivial⟩⟩⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false)]) 15
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true), (4, false), (6, true), (8, false)]) 5 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_9⟩⟩⟩⟩)
private lemma ok_11 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true)]) 12
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (2, true), (2, true)]) 4 false pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨⟨ok_10, trivial⟩, trivial⟩⟩)
private lemma ok_13 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) 10
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true)]) 2 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨ok_12, ⟨ok_11, trivial⟩⟩)
private lemma ok_14 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 9
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 2 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨trivial, ok_13⟩)
private lemma ok_15 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 1 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ok_7⟩⟩)
private lemma ok_16 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true), (0, true)]) 1 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩)
private lemma ok_17 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true), (1, true), (3, true)]) 4
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, false), (0, true), (1, true), (3, true)]) 0 false pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨ok_4, ⟨trivial, ⟨⟨trivial, ⟨trivial, ok_1⟩⟩, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩)
private lemma ok_18 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H3855 T3855) [(0, false), (0, true)])
      (walkML (initML H3855) [(0, false), (0, true)])
      (walkML (initML T3855) [(0, false), (0, true)]) 1 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨ok_17, ⟨ok_16, ⟨trivial, ⟨ok_15, ⟨trivial, ⟨trivial, ok_14⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, false), (1, true), (3, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, false), (1, true), (3, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, false), (1, true), (3, true)]) 0 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨ok_21, ⟨trivial, ⟨ok_20, ⟨trivial, ⟨trivial, ⟨trivial, ok_19⟩⟩⟩⟩⟩⟩)
private lemma ok_27 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false), (3, true), (7, true)]) 4
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML H3855) [(0, true), (1, false), (3, true), (7, true)])
      (walkML (initML T3855) [(0, true), (1, false), (3, true), (7, true)]) 0 true pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨⟨trivial, ⟨trivial, ⟨ok_25, trivial⟩⟩⟩, ok_26⟩)
private lemma ok_28 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, false)])
      (walkML (initML H3855) [(0, true), (1, false)])
      (walkML (initML T3855) [(0, true), (1, false)]) 3 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨trivial, ok_23⟩, ⟨⟨trivial, ⟨trivial, ok_24⟩⟩, ok_27⟩⟩)
private lemma ok_34 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true)]) 14
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false), (5, false), (4, true), (0, false), (1, true), (2, true), (3, true), (7, true), (9, true)]) 5 true pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_32, trivial⟩, ok_33⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)]) 6 false pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_38, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_37⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_45 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)]) 26
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)]) 1 true pcut_45.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_45 non_45 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_44⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_46 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)]) 11
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)]) 6 false pcut_46.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_46 non_46 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_42⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_43⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, ok_45⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_49 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)]) 7
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)]) 5 true pcut_49.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_49 non_49 ⟨⟨⟨trivial, ⟨ok_46, trivial⟩⟩, ok_47⟩, ok_48⟩)
private lemma ok_51 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true)]) 5
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, false), (6, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, false), (6, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, false), (6, true)]) 8 true pcut_51.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_51 non_51 ⟨ok_50, ⟨⟨⟨⟨trivial, ⟨ok_39, trivial⟩⟩, ok_40⟩, ok_41⟩, ok_49⟩⟩)
private lemma ok_55 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false)]) 10
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true), (0, true), (1, false), (3, false), (1, false)]) 3 false pcut_55.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_55 non_55 ⟨trivial, ⟨trivial, ok_54⟩⟩)
private lemma ok_56 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)]) 6
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true), (6, true), (9, true)]) 0 true pcut_56.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_56 non_56 ⟨⟨⟨⟨ok_55, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_58 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true), (4, true)]) 4
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true), (4, true)]) 6 false pcut_58.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_58 non_58 ⟨trivial, ⟨trivial, ok_52⟩⟩)
private lemma ok_59 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3855 T3855) [(0, true), (1, true), (3, true)])
      (walkML (initML H3855) [(0, true), (1, true), (3, true)])
      (walkML (initML T3855) [(0, true), (1, true), (3, true)]) 4 false pcut_59.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_59 non_59 ⟨⟨⟨⟨ok_29, trivial⟩, ok_30⟩, ok_31⟩, ⟨⟨⟨ok_35, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_34⟩⟩⟩⟩⟩⟩, trivial⟩⟩, ok_36⟩, ok_51⟩⟩)
private lemma ok_60 :
    checkChild allOrds_3855 faces_3855 (walkB rootBox []) 0
      (walkP (mulMask 10 H3855 T3855) [])
      (walkML (initML H3855) [])
      (walkML (initML T3855) []) 0 true pcut_60.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_60 non_60 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_22⟩⟩⟩, ok_28⟩, ⟨trivial, ⟨ok_59, ⟨ok_58, ⟨ok_57, ⟨⟨ok_53, trivial⟩, ok_56⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H3855 T3855 allOrds_3855 faces_3855 pcut_61.toTree = true :=
  checkSWAR_of_cut pcut_61 non_61 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩, ⟨trivial, ok_18⟩⟩, ok_60⟩

theorem t3855_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3855) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3855) (ord9Steps := ord9_3855)
    (faces := faces_3855) (tr := pcut_61.toTree) ht hr hn h11 hp
  · intro q
    rw [H3855_eq, T3855_eq]
    exact hdom_3855 q
  · exact hord9_3855
  · rw [H3855_eq, T3855_eq]
    exact hfaces_3855
  · rw [H3855_eq, T3855_eq, allOrds_3855_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3855
