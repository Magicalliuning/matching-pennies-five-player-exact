import TenSWAR9662Common
import TenSWAR9662P0
import TenSWAR9662P1
import TenSWAR9662P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9662 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9662_eq : assemble ten t9662.rows true = H9662 := by decide
private lemma T9662_eq : assemble ten t9662.rows false = T9662 := by decide

private lemma allOrds_9662_eq :
    symOrds_9662 ++ ord9_9662.map (fun s => (s.u, s.l)) = allOrds_9662 := rfl

private def rot9662 : Fin 10 → Fin 10 := ![4, 6, 1, 5, 7, 2, 3, 9, 0, 8]
private def refl9662 : Fin 10 → Fin 10 := ![0, 6, 3, 2, 8, 5, 1, 9, 4, 7]
private lemma hdom_9662 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9662) = Bundles.avg q (Bundles.ind ∘ read H9662) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9662) = Bundles.avg q (Bundles.ind ∘ read T9662) ∧
      ∀ s ∈ symOrds_9662, (q' s.1 : ℝ) ≤ q' s.2 := by
  have hrot : checkSymPerm H9662 T9662 rot9662 = true := by decide
  have hrefl : checkSymPerm H9662 T9662 refl9662 = true := by decide
  obtain ⟨q', hH, hT, h01, h02, h03, h04, h14⟩ :=
    sym_d5_min (i0 := 0) (i1 := 4) (i2 := 7) (i3 := 9) (i4 := 8)
      hrot hrefl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9662, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h04
  · exact h03
  · exact h14

private lemma hord9_9662 : ord9_9662.all (checkOrd9 t9662) = true := by decide

private lemma hfaces_9662 : faces_9662.all (checkFace H9662 T9662) = true := by decide

private lemma ok_5 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, false)]) 2
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, false)])
      (walkML (initML H9662) [(1, true), (2, false)])
      (walkML (initML T9662) [(1, true), (2, false)]) 3 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨ok_4, ⟨trivial, ⟨trivial, ⟨ok_3, trivial⟩⟩⟩⟩)
private lemma ok_12 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true)]) 15
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true), (5, false), (7, true), (9, false), (1, true), (3, true)]) 4 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_11, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_10⟩, trivial⟩⟩⟩⟩, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true)]) 10
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, false), (2, false), (6, true)]) 5 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_12, trivial⟩⟩⟩, trivial⟩⟩)
private lemma ok_18 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true)]) 29
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true), (5, true), (1, true), (4, false), (6, false), (7, true), (8, true)]) 9 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_17, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_19 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true)]) 23
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true), (2, true), (0, false), (3, true)]) 5 true pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_18⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_20 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true)]) 20
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false), (6, false), (7, true), (8, true), (9, false), (3, true), (7, true), (8, true)]) 2 false pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ok_15⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_21 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false)]) 13
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false), (1, true), (4, false), (8, true), (5, false)]) 6 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_20, ⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_16⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, ok_19⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false)]) 9
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true), (6, true), (2, false)]) 1 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨⟨trivial, ⟨⟨ok_21, trivial⟩, trivial⟩⟩, trivial⟩)
private lemma ok_24 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true)]) 7
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false), (9, true), (7, true)]) 6 true pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨⟨trivial, ok_22⟩, ⟨ok_23, trivial⟩⟩)
private lemma ok_26 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true), (5, true), (0, false)]) 5
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true), (5, true), (0, false)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true), (5, true), (0, false)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true), (5, true), (0, false)]) 9 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨ok_9, ⟨trivial, ok_8⟩⟩, trivial⟩)
private lemma ok_28 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true), (2, true), (3, true)]) 3
      (walkP (mulMask 10 H9662 T9662) [(1, true), (2, true), (3, true)])
      (walkML (initML H9662) [(1, true), (2, true), (3, true)])
      (walkML (initML T9662) [(1, true), (2, true), (3, true)]) 5 true pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨ok_26, ⟨ok_25, ⟨⟨⟨trivial, ⟨ok_13, trivial⟩⟩, ok_14⟩, ok_24⟩⟩⟩, ok_27⟩)
private lemma ok_29 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox [(1, true)]) 1
      (walkP (mulMask 10 H9662 T9662) [(1, true)])
      (walkML (initML H9662) [(1, true)])
      (walkML (initML T9662) [(1, true)]) 2 true pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨trivial, ⟨trivial, ⟨trivial, ok_6⟩⟩⟩, ⟨⟨trivial, ⟨ok_7, trivial⟩⟩, ok_28⟩⟩)
private lemma ok_30 :
    checkChild allOrds_9662 faces_9662 (walkB rootBox []) 0
      (walkP (mulMask 10 H9662 T9662) [])
      (walkML (initML H9662) [])
      (walkML (initML T9662) []) 1 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨ok_2, ⟨ok_1, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_0, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H9662 T9662 allOrds_9662 faces_9662 pcut_31.toTree = true :=
  checkSWAR_of_cut pcut_31 non_31 ⟨ok_30, ⟨⟨trivial, ok_5⟩, ok_29⟩⟩

theorem t9662_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9662) : False := by
  apply swar_impossible (symOrds := symOrds_9662) (ord9Steps := ord9_9662)
    (faces := faces_9662) (tr := pcut_31.toTree) ht hr hn h11 hp
  · intro q
    rw [H9662_eq, T9662_eq]
    exact hdom_9662 q
  · exact hord9_9662
  · rw [H9662_eq, T9662_eq]
    exact hfaces_9662
  · rw [H9662_eq, T9662_eq, allOrds_9662_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9662
