import TenF3SWAR0Common
import TenF3SWAR0P0
import TenF3SWAR0P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t0 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H0_eq : assemble ten t0.rows true = H0 := by decide
private lemma T0_eq : assemble ten t0.rows false = T0 := by decide

private lemma allOrds_0_eq :
    symOrds_0 ++ ord9_0.map (fun s => (s.u, s.l)) = allOrds_0 := rfl

private def σ12 : Fin 10 → Fin 10 := ![0, 2, 1, 3, 5, 4, 7, 6, 8, 9]
private lemma hdom_0 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H0) = Bundles.avg q (Bundles.ind ∘ read H0) ∧
      Bundles.avg q' (Bundles.ind ∘ read T0) = Bundles.avg q (Bundles.ind ∘ read T0) ∧
      ∀ s ∈ symOrds_0, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H0 T0 σ12 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 2) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_0, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_0 : ord9_0.all (checkOrd9 t0) = true := by decide

private lemma hfaces_0 : faces_0.all (checkFaceSub H0 T0) = true := by decide

private lemma ok_4 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false)]) 13
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false)]) 5 false pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_3, ⟨trivial, ⟨trivial, ok_2⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩)
private lemma ok_5 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true)]) 8
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true), (0, true), (4, true), (5, true)]) 8 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨⟨⟨⟨⟨ok_4, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_7 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false), (1, true), (2, true), (9, false), (3, true)]) 5
      (walkP (mulMask 10 H0 T0) [(0, false), (1, true), (2, true), (9, false), (3, true)])
      (walkML (initML H0) [(0, false), (1, true), (2, true), (9, false), (3, true)])
      (walkML (initML T0) [(0, false), (1, true), (2, true), (9, false), (3, true)]) 0 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨⟨ok_1, trivial⟩, ⟨ok_6, ⟨trivial, ok_5⟩⟩⟩)
private lemma ok_9 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H0 T0) [(0, false)])
      (walkML (initML H0) [(0, false)])
      (walkML (initML T0) [(0, false)]) 1 true pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ok_0⟩, ok_7⟩⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_8, trivial⟩⟩⟩⟩⟩⟩)
private lemma ok_14 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true)]) 17
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true), (4, false), (7, false), (6, false), (9, false), (5, false), (3, true)]) 8 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_10⟩, trivial⟩⟩⟩⟩, ⟨trivial, ⟨⟨⟨trivial, ok_11⟩, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_13, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_12, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_15 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true)]) 11
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true), (5, true), (8, true)]) 4 false pcut_15.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_15 non_15 ⟨⟨⟨⟨⟨trivial, ⟨ok_14, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_16 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true)]) 9
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false), (1, true), (2, true), (9, false), (4, true)]) 5 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨ok_15, trivial⟩⟩)
private lemma ok_18 :
    checkChild allOrds_0 faces_0 (walkB rootBox [(0, true), (1, true), (2, true), (3, true), (0, false)]) 5
      (walkP (mulMask 10 H0 T0) [(0, true), (1, true), (2, true), (3, true), (0, false)])
      (walkML (initML H0) [(0, true), (1, true), (2, true), (3, true), (0, false)])
      (walkML (initML T0) [(0, true), (1, true), (2, true), (3, true), (0, false)]) 1 true pcut_18.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_18 non_18 ⟨trivial, ⟨⟨ok_17, ⟨trivial, ok_16⟩⟩, trivial⟩⟩)
private lemma ok_19 :
    checkChild allOrds_0 faces_0 (walkB rootBox []) 0
      (walkP (mulMask 10 H0 T0) [])
      (walkML (initML H0) [])
      (walkML (initML T0) []) 0 true pcut_19.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_19 non_19 ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_18⟩, trivial⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H0 T0 allOrds_0 faces_0 pcut_20.toTree = true :=
  checkSWAR_of_cut pcut_20 non_20 ⟨⟨trivial, ok_9⟩, ok_19⟩

theorem t0_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t0) : False := by
  apply swar_sub_impossible (symOrds := symOrds_0) (ord9Steps := ord9_0)
    (faces := faces_0) (tr := pcut_20.toTree) ht hr hn h11 hp
  · intro q
    rw [H0_eq, T0_eq]
    exact hdom_0 q
  · exact hord9_0
  · rw [H0_eq, T0_eq]
    exact hfaces_0
  · rw [H0_eq, T0_eq, allOrds_0_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR0
