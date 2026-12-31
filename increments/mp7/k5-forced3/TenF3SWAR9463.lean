import TenF3SWAR9463Common
import TenF3SWAR9463P0
import TenF3SWAR9463P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t9463 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H9463_eq : assemble ten t9463.rows true = H9463 := by decide
private lemma T9463_eq : assemble ten t9463.rows false = T9463 := by decide

private lemma allOrds_9463_eq :
    symOrds_9463 ++ ord9_9463.map (fun s => (s.u, s.l)) = allOrds_9463 := rfl

private def σ01 : Fin 10 → Fin 10 := ![1, 0, 2, 4, 3, 5, 6, 8, 7, 9]
private def σ16 : Fin 10 → Fin 10 := ![0, 6, 7, 9, 4, 5, 1, 2, 8, 3]
private lemma hdom_9463 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H9463) = Bundles.avg q (Bundles.ind ∘ read H9463) ∧
      Bundles.avg q' (Bundles.ind ∘ read T9463) = Bundles.avg q (Bundles.ind ∘ read T9463) ∧
      ∀ s ∈ symOrds_9463, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H9463 T9463 σ01 = true := by decide
  have h2 : checkSymPerm H9463 T9463 σ16 = true := by decide
  obtain ⟨q', hH, hT, hab, hbc, _, _⟩ := sym_s3_sort (a := 0) (b := 1) (c := 6)
    h1 h2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_9463, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hab
  · exact hbc

private lemma hord9_9463 : ord9_9463.all (checkOrd9 t9463) = true := by decide

private lemma hfaces_9463 : faces_9463.all (checkFaceSub H9463 T9463) = true := by decide

private lemma ok_4 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true)]) 21
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true), (8, true), (4, true), (5, false), (0, true), (9, true)]) 8 false pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨trivial, ⟨ok_3, trivial⟩⟩⟩)
private lemma ok_5 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true)]) 16
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true), (4, false), (0, true), (1, true), (6, true), (3, true), (4, true), (9, true), (3, true), (5, true), (1, true), (6, true)]) 8 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_0⟩⟩, trivial⟩, trivial⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_1⟩, trivial⟩⟩⟩⟩⟩⟩, ok_2⟩⟩⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨ok_4, trivial⟩⟩⟩, trivial⟩⟩)
private lemma ok_7 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, false), (5, false), (8, false), (1, true), (6, true)]) 5
      (walkP (mulMask 10 H9463 T9463) [(0, false), (5, false), (8, false), (1, true), (6, true)])
      (walkML (initML H9463) [(0, false), (5, false), (8, false), (1, true), (6, true)])
      (walkML (initML T9463) [(0, false), (5, false), (8, false), (1, true), (6, true)]) 4 false pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_6, ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true)]) 17
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true), (4, false), (8, false), (5, false), (4, true), (7, true), (3, true), (9, true), (5, true)]) 8 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_9, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_11 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true)]) 9
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true), (0, false), (1, true)]) 4 false pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_10⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_12 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true)]) 7
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true), (6, true), (6, true)]) 0 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨ok_11, trivial⟩⟩)
private lemma ok_13 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, false), (9, true)]) 5
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, false), (9, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, false), (9, true)]) 6 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨ok_12, trivial⟩⟩)
private lemma ok_15 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true)]) 16
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true), (4, false), (8, false), (7, false), (4, true), (0, false), (1, true), (3, true), (6, true), (5, true)]) 8 true pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_14, trivial⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩⟩)
private lemma ok_16 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true)]) 7
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true), (2, true), (9, true), (5, false), (3, true)]) 4 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_15⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_17 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox [(0, true), (1, true), (6, true)]) 3
      (walkP (mulMask 10 H9463 T9463) [(0, true), (1, true), (6, true)])
      (walkML (initML H9463) [(0, true), (1, true), (6, true)])
      (walkML (initML T9463) [(0, true), (1, true), (6, true)]) 2 true pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨trivial, ⟨⟨trivial, ⟨ok_16, trivial⟩⟩, trivial⟩⟩)
private lemma ok_18 :
    checkChild allOrds_9463 faces_9463 (walkB rootBox []) 0
      (walkP (mulMask 10 H9463 T9463) [])
      (walkML (initML H9463) [])
      (walkML (initML T9463) []) 0 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_8, trivial⟩, ⟨trivial, ok_13⟩⟩, ok_17⟩⟩⟩)
private lemma ok_root :
    checkSWAR H9463 T9463 allOrds_9463 faces_9463 pcut_19.toTree = true :=
  checkSWAR_of_cut pcut_19 non_19 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩, trivial⟩, trivial⟩, ok_18⟩

theorem t9463_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t9463) : False := by
  apply swar_sub_impossible (symOrds := symOrds_9463) (ord9Steps := ord9_9463)
    (faces := faces_9463) (tr := pcut_19.toTree) ht hr hn h11 hp
  · intro q
    rw [H9463_eq, T9463_eq]
    exact hdom_9463 q
  · exact hord9_9463
  · rw [H9463_eq, T9463_eq]
    exact hfaces_9463
  · rw [H9463_eq, T9463_eq, allOrds_9463_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR9463
