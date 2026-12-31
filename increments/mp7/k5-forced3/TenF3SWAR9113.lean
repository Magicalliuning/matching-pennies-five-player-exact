import TenF3SWAR9113Common
import TenF3SWAR9113P0
import TenF3SWAR9113P1
import TenF3SWAR9113P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9113 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H9113_eq : assemble ten t9113.rows true = H9113 := by decide
private lemma T9113_eq : assemble ten t9113.rows false = T9113 := by decide

private lemma allOrds_9113_eq :
    symOrds_9113 ++ ord9_9113.map (fun s => (s.u, s.l)) = allOrds_9113 := rfl

private def σ01 : Fin 10 → Fin 10 := ![1, 0, 2, 4, 3, 5, 6, 8, 7, 9]
private def σ16 : Fin 10 → Fin 10 := ![0, 6, 7, 9, 4, 5, 1, 2, 8, 3]
private lemma hdom_9113 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9113) = Bundles.avg q (Bundles.ind ∘ read H9113) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9113) = Bundles.avg q (Bundles.ind ∘ read T9113) ∧
      ∀ s ∈ symOrds_9113, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9113 T9113 σ01 = true := by decide
  have h2 : checkSymPerm H9113 T9113 σ16 = true := by decide
  obtain ⟨q', hH, hT, hab, hbc, _, _⟩ := sym_s3_sort (a := 0) (b := 1) (c := 6)
    h1 h2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9113, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hab
  · exact hbc

private lemma hord9_9113 : ord9_9113.all (checkOrd9 t9113) = true := by decide

private lemma hfaces_9113 : faces_9113.all (checkFaceSub H9113 T9113) = true := by decide

private lemma ok_1 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true)]) 12
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true)])
      (walkML (initML H9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true)])
      (walkML (initML T9113) [(0, false), (4, false), (5, false), (8, false), (1, true), (6, true), (4, true), (0, true), (1, true), (3, true), (6, true), (9, true)]) 5 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_0, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_2 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false), (5, false)]) 3
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false), (5, false)])
      (walkML (initML H9113) [(0, false), (4, false), (5, false)])
      (walkML (initML T9113) [(0, false), (4, false), (5, false)]) 8 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_1⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_4 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, false), (4, false)]) 2
      (walkP (mulMask 10 H9113 T9113) [(0, false), (4, false)])
      (walkML (initML H9113) [(0, false), (4, false)])
      (walkML (initML T9113) [(0, false), (4, false)]) 5 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨ok_3, trivial⟩)
private lemma ok_9 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false)]) 6
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, false)]) 6 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨⟨trivial, ok_6⟩, ⟨⟨trivial, ok_7⟩, ok_8⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false)]) 16
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false), (0, false), (4, false), (8, true), (3, false), (2, false), (7, false)]) 9 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨ok_12, ⟨trivial, ⟨ok_11, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ok_10⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_14 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false)]) 10
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, false), (3, true), (4, false)]) 0 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨trivial, ⟨⟨⟨⟨ok_13, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_20 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false)]) 17
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false), (0, false), (3, false), (4, false), (8, false), (2, false), (7, false)]) 9 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_16, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨ok_17, trivial⟩⟩, trivial⟩, trivial⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨ok_19, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_18⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_21 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false)]) 11
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false), (8, true), (3, true), (5, true), (4, false)]) 0 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨⟨⟨⟨⟨⟨ok_20, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_23 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true), (5, true), (7, false)]) 8 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨ok_22, ⟨⟨ok_21, trivial⟩, trivial⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, false), (9, true)]) 5 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨⟨ok_15, ⟨⟨ok_14, trivial⟩, trivial⟩⟩, ok_23⟩, ⟨trivial, ok_24⟩⟩)
private lemma ok_29 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true)]) 14
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (3, true), (9, true)]) 5 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_27, trivial⟩, ok_28⟩⟩⟩⟩⟩⟩)
private lemma ok_30 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)]) 10
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false)]) 5 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_29⟩⟩⟩⟩)
private lemma ok_31 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false)]) 7
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true), (0, false)]) 1 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨⟨ok_30, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_33 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true)]) 6
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true), (6, true)]) 0 true pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨trivial, ⟨trivial, ok_32⟩⟩)
private lemma ok_34 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (6, true)]) 5
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true), (2, true), (6, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true), (2, true), (6, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true), (2, true), (6, true)]) 6 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨ok_26, trivial⟩)
private lemma ok_36 :
    checkChild allOrds_9113 faces_9113 (walkB rootBox [(0, true), (1, true), (6, true)]) 3
      (walkP (mulMask 10 H9113 T9113) [(0, true), (1, true), (6, true)])
      (walkML (initML H9113) [(0, true), (1, true), (6, true)])
      (walkML (initML T9113) [(0, true), (1, true), (6, true)]) 2 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨⟨trivial, ⟨⟨trivial, ok_5⟩, trivial⟩⟩, ⟨⟨trivial, ok_9⟩, ok_25⟩⟩)
private lemma ok_root :
    checkSWAR H9113 T9113 allOrds_9113 faces_9113 pcut_37.toTree = true :=
  checkSWAR_of_cut pcut_37 non_37 ⟨⟨⟨⟨ok_2, trivial⟩, ok_4⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨ok_36, ⟨ok_35, ⟨ok_34, ⟨⟨trivial, ok_31⟩, ok_33⟩⟩⟩⟩⟩⟩⟩

theorem t9113_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9113) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9113) (ord9Steps := ord9_9113)
    (faces := faces_9113) (tr := pcut_37.toTree) ht hr hn h11 hp
  · intro q
    rw [H9113_eq, T9113_eq]
    exact hdom_9113 q
  · exact hord9_9113
  · rw [H9113_eq, T9113_eq]
    exact hfaces_9113
  · rw [H9113_eq, T9113_eq, allOrds_9113_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9113
