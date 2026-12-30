import TenSWAR9710Common
import TenSWAR9710P0
import TenSWAR9710P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9710 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9710_eq : assemble ten t9710.rows true = H9710 := by decide
private lemma T9710_eq : assemble ten t9710.rows false = T9710 := by decide

private lemma allOrds_9710_eq :
    symOrds_9710 ++ ord9_9710.map (fun s => (s.u, s.l)) = allOrds_9710 := rfl

private def σ03 : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]
private def σ36 : Fin 10 → Fin 10 := ![0, 9, 2, 6, 4, 8, 3, 7, 5, 1]
private def σ67 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_9710 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9710) = Bundles.avg q (Bundles.ind ∘ read H9710) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9710) = Bundles.avg q (Bundles.ind ∘ read T9710) ∧
      ∀ s ∈ symOrds_9710, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9710 T9710 σ03 = true := by decide
  have h2 : checkSymPerm H9710 T9710 σ36 = true := by decide
  have h3 : checkSymPerm H9710 T9710 σ67 = true := by decide
  obtain ⟨q', hH, hT, hab, hbc, hcd⟩ := sym_s4_sort (a := 0) (b := 3) (c := 6) (d := 7)
    h1 h2 h3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9710, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hab
  · exact hbc
  · exact hcd

private lemma hord9_9710 : ord9_9710.all (checkOrd9 t9710) = true := by decide

private lemma hfaces_9710 : faces_9710.all (checkFace H9710 T9710) = true := by decide

private lemma ok_1 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true)]) 17
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false), (4, false), (9, true), (0, false), (9, false), (1, false), (2, false), (4, false), (5, false), (8, true)]) 3 false pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_2 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false)]) 8
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, false)]) 4 false pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨ok_1, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_4 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false)]) 27
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false), (2, false), (4, false), (5, false), (0, false), (3, false), (6, true), (7, true), (0, true), (3, true), (1, false)]) 2 false pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨ok_3, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_5 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false)]) 17
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true), (9, true), (4, false), (1, false), (2, false), (4, false), (5, false), (8, false), (9, false), (1, false)]) 2 false pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_4, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_6 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true)]) 8
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, false), (8, true)]) 9 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok_5, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_8 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true)]) 7
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false), (2, true)]) 4 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok_7, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_9 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)]) 6
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false), (5, false)]) 2 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨⟨ok_2, trivial⟩, ⟨trivial, ok_6⟩⟩)
private lemma ok_10 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, false)]) 5
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, false)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, false)]) 5 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨ok_9, ⟨trivial, ok_8⟩⟩)
private lemma ok_12 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (1, true)]) 5
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true), (1, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true), (1, true)]) 5 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok_11, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_13 :
    checkChild allOrds_9710 faces_9710 (walkB rootBox [(0, true), (3, true), (6, true), (7, true)]) 4
      (walkP (mulMask 10 H9710 T9710) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9710) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9710) [(0, true), (3, true), (6, true), (7, true)]) 1 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ok_12⟩)
private lemma ok_root :
    checkSWAR H9710 T9710 allOrds_9710 faces_9710 pcut_14.toTree = true :=
  checkSWAR_of_cut pcut_14 non_14 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_10, trivial⟩, ok_13⟩⟩⟩⟩⟩

theorem t9710_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9710) : False := by
  apply swar_impossible (symOrds := symOrds_9710) (ord9Steps := ord9_9710)
    (faces := faces_9710) (tr := pcut_14.toTree) ht hr hn h11 hp
  · intro q
    rw [H9710_eq, T9710_eq]
    exact hdom_9710 q
  · exact hord9_9710
  · rw [H9710_eq, T9710_eq]
    exact hfaces_9710
  · rw [H9710_eq, T9710_eq, allOrds_9710_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9710
