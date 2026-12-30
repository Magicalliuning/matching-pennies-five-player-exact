import TenSWAR9668Common
import TenSWAR9668P0
import TenSWAR9668P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9668 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR

private lemma H9668_eq : assemble ten t9668.rows true = H9668 := by decide
private lemma T9668_eq : assemble ten t9668.rows false = T9668 := by decide

private lemma allOrds_9668_eq :
    symOrds_9668 ++ ord9_9668.map (fun s => (s.u, s.l)) = allOrds_9668 := rfl

private def σ03 : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]
private def σ36 : Fin 10 → Fin 10 := ![0, 9, 2, 6, 4, 8, 3, 7, 5, 1]
private lemma hdom_9668 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9668) = Bundles.avg q (Bundles.ind ∘ read H9668) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9668) = Bundles.avg q (Bundles.ind ∘ read T9668) ∧
      ∀ s ∈ symOrds_9668, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9668 T9668 σ03 = true := by decide
  have h2 : checkSymPerm H9668 T9668 σ36 = true := by decide
  obtain ⟨q', hH, hT, hab, hbc, _, _⟩ := sym_s3_sort (a := 0) (b := 3) (c := 6)
    h1 h2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9668, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hab
  · exact hbc

private lemma hord9_9668 : ord9_9668.all (checkOrd9 t9668) = true := by decide

private lemma hfaces_9668 : faces_9668.all (checkFace H9668 T9668) = true := by decide

private lemma ok_2 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 18
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 8 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_0⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_1, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_3 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true)]) 16
      (walkP (mulMask 10 H9668 T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, false), (2, false), (5, false), (8, false), (3, true), (6, true), (4, false), (1, true), (7, true), (9, true), (4, true), (0, true), (1, true), (3, true), (6, true), (7, true)]) 9 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ok_2⟩⟩)
private lemma ok_8 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true)]) 8
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false), (0, true), (3, true), (6, true), (7, true)]) 0 false pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨⟨trivial, ok_7⟩, trivial⟩)
private lemma ok_9 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, false)]) 4
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, false)]) 0 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_8, trivial⟩⟩⟩⟩)
private lemma ok_11 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 18
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true), (9, true), (5, true)]) 8 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_10⟩⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_12 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true)]) 16
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false), (1, true), (8, false), (4, false), (5, false), (2, false), (9, true), (4, true), (1, true), (3, true), (6, true), (7, true)]) 9 true pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ok_11⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, false)]) 5
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, false)]) 1 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_12⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_15 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)]) 9
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true), (0, true), (3, true), (6, true), (7, false), (0, false)]) 3 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨ok_14, trivial⟩)
private lemma ok_18 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox [(0, true), (3, true), (6, true), (7, true)]) 4
      (walkP (mulMask 10 H9668 T9668) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML H9668) [(0, true), (3, true), (6, true), (7, true)])
      (walkML (initML T9668) [(0, true), (3, true), (6, true), (7, true)]) 0 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_15, trivial⟩, ok_16⟩, ⟨trivial, ok_17⟩⟩⟩⟩)
private lemma ok_19 :
    checkChild allOrds_9668 faces_9668 (walkB rootBox []) 0
      (walkP (mulMask 10 H9668 T9668) [])
      (walkML (initML H9668) [])
      (walkML (initML T9668) []) 0 false pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_root :
    checkSWAR H9668 T9668 allOrds_9668 faces_9668 pcut_20.toTree = true :=
  checkSWAR_of_cut pcut_20 non_20 ⟨ok_19, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_6, ⟨trivial, ⟨trivial, ⟨ok_5, ⟨ok_4, trivial⟩⟩⟩⟩⟩, ok_9⟩, ⟨⟨trivial, ok_13⟩, ok_18⟩⟩⟩⟩⟩

theorem t9668_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9668) : False := by
  apply swar_impossible (symOrds := symOrds_9668) (ord9Steps := ord9_9668)
    (faces := faces_9668) (tr := pcut_20.toTree) ht hr hn h11 hp
  · intro q
    rw [H9668_eq, T9668_eq]
    exact hdom_9668 q
  · exact hord9_9668
  · rw [H9668_eq, T9668_eq]
    exact hfaces_9668
  · rw [H9668_eq, T9668_eq, allOrds_9668_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR9668
