import TenF3SWAR3888Common
import TenF3SWAR3888P0
import TenF3SWAR3888P1
import TenF3SWAR3888P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3888 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3888_eq : assemble ten t3888.rows true = H3888 := by decide
private lemma T3888_eq : assemble ten t3888.rows false = T3888 := by decide

private lemma allOrds_3888_eq :
    symOrds_3888 ++ ord9_3888.map (fun s => (s.u, s.l)) = allOrds_3888 := rfl

private def σ13 : Fin 10 → Fin 10 := ![0, 3, 7, 1, 4, 8, 9, 2, 5, 6]
private lemma hdom_3888 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3888) = Bundles.avg q (Bundles.ind ∘ read H3888) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3888) = Bundles.avg q (Bundles.ind ∘ read T3888) ∧
      ∀ s ∈ symOrds_3888, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H3888 T3888 σ13 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 3) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_3888, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_3888 : ord9_3888.all (checkOrd9 t3888) = true := by decide

private lemma hfaces_3888 : faces_3888.all (checkFaceSub H3888 T3888) = true := by decide

private lemma ok_5 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 7
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 1 true pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨ok_4, trivial⟩⟩)
private lemma ok_6 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true), (0, true)]) 1 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨⟨trivial, ok_3⟩, ok_5⟩⟩)
private lemma ok_7 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false), (0, true), (1, true), (3, true)]) 4
      (walkP (mulMask 10 H3888 T3888) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3888) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3888) [(0, false), (0, true), (1, true), (3, true)]) 0 false pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨ok_1, ⟨trivial, ⟨ok_0, trivial⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3888 T3888) [(0, false)])
      (walkML (initML H3888) [(0, false)])
      (walkML (initML T3888) [(0, false)]) 0 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ⟨ok_7, ⟨⟨ok_2, trivial⟩, ok_6⟩⟩⟩⟩)
private lemma ok_11 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, false), (3, true)])
      (walkML (initML H3888) [(0, true), (1, false), (3, true)])
      (walkML (initML T3888) [(0, true), (1, false), (3, true)]) 7 true pcut_11.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_11 non_11 ⟨trivial, ⟨trivial, ok_10⟩⟩)
private lemma ok_14 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, false), (9, false)]) 3 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨⟨⟨trivial, ⟨trivial, ok_13⟩⟩, trivial⟩, trivial⟩)
private lemma ok_21 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)]) 15
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)]) 6 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_20, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_19⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_22 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)]) 8
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)]) 6 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨ok_21, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩)
private lemma ok_29 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true)]) 18
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (9, false), (0, false), (5, false), (7, false), (9, false), (1, false), (3, true), (4, true)]) 7 false pcut_29.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_29 non_29 ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_25, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_26, trivial⟩, trivial⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_28, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_27, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩)
private lemma ok_30 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)]) 9
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)]) 6 false pcut_30.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_30 non_30 ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_29, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)]) 7
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true)]) 6 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨⟨ok_24, trivial⟩, ⟨ok_30, trivial⟩⟩)
private lemma ok_32 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false)]) 5
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true), (2, true), (7, false)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true), (2, true), (7, false)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true), (2, true), (7, false)]) 5 false pcut_32.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_32 non_32 ⟨trivial, ⟨⟨trivial, ok_22⟩, ok_23⟩⟩)
private lemma ok_34 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3888 T3888) [(0, true), (1, true), (3, true)])
      (walkML (initML H3888) [(0, true), (1, true), (3, true)])
      (walkML (initML T3888) [(0, true), (1, true), (3, true)]) 2 false pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨⟨trivial, ok_14⟩, ⟨ok_18, ⟨trivial, ⟨ok_17, ⟨⟨ok_15, trivial⟩, ok_16⟩⟩⟩⟩⟩)
private lemma ok_35 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H3888 T3888) [(0, true)])
      (walkML (initML H3888) [(0, true)])
      (walkML (initML T3888) [(0, true)]) 1 true pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨trivial, ⟨ok_34, ⟨⟨ok_32, ⟨trivial, ⟨trivial, ok_31⟩⟩⟩, ok_33⟩⟩⟩)
private lemma ok_36 :
    checkChild allOrds_3888 faces_3888 (walkB rootBox []) 0
      (walkP (mulMask 10 H3888 T3888) [])
      (walkML (initML H3888) [])
      (walkML (initML T3888) []) 0 false pcut_36.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_36 non_36 ⟨trivial, ok_8⟩)
private lemma ok_root :
    checkSWAR H3888 T3888 allOrds_3888 faces_3888 pcut_37.toTree = true :=
  checkSWAR_of_cut pcut_37 non_37 ⟨ok_36, ⟨⟨ok_12, ⟨⟨trivial, ok_9⟩, ok_11⟩⟩, ok_35⟩⟩

theorem t3888_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3888) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3888) (ord9Steps := ord9_3888)
    (faces := faces_3888) (tr := pcut_37.toTree) ht hr hn h11 hp
  · intro q
    rw [H3888_eq, T3888_eq]
    exact hdom_3888 q
  · exact hord9_3888
  · rw [H3888_eq, T3888_eq]
    exact hfaces_3888
  · rw [H3888_eq, T3888_eq, allOrds_3888_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3888
