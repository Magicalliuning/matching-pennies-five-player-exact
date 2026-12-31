import TenF3SWAR3857Common
import TenF3SWAR3857P0
import TenF3SWAR3857P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3857 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3857_eq : assemble ten t3857.rows true = H3857 := by decide
private lemma T3857_eq : assemble ten t3857.rows false = T3857 := by decide

private lemma allOrds_3857_eq :
    symOrds_3857 ++ ord9_3857.map (fun s => (s.u, s.l)) = allOrds_3857 := rfl

private def σ13 : Fin 10 → Fin 10 := ![0, 3, 7, 1, 4, 8, 9, 2, 5, 6]
private lemma hdom_3857 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3857) = Bundles.avg q (Bundles.ind ∘ read H3857) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3857) = Bundles.avg q (Bundles.ind ∘ read T3857) ∧
      ∀ s ∈ symOrds_3857, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H3857 T3857 σ13 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 3) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_3857, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_3857 : ord9_3857.all (checkOrd9 t3857) = true := by decide

private lemma hfaces_3857 : faces_3857.all (checkFaceSub H3857 T3857) = true := by decide

private lemma ok_3 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true), (1, true), (3, true)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3857) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3857) [(0, false), (0, true), (1, true), (3, true)]) 4 true pcut_3.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_3 non_3 ⟨trivial, ⟨trivial, ok_2⟩⟩)
private lemma ok_4 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, false), (0, true)]) 2
      (walkP (mulMask 10 H3857 T3857) [(0, false), (0, true)])
      (walkML (initML H3857) [(0, false), (0, true)])
      (walkML (initML T3857) [(0, false), (0, true)]) 1 true pcut_4.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_4 non_4 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ok_0⟩⟩, ⟨trivial, ok_1⟩⟩, ok_3⟩⟩)
private lemma ok_8 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false), (3, true)]) 3
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false), (3, true)])
      (walkML (initML H3857) [(0, true), (1, false), (3, true)])
      (walkML (initML T3857) [(0, true), (1, false), (3, true)]) 7 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨trivial, ok_7⟩⟩)
private lemma ok_9 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, false)])
      (walkML (initML H3857) [(0, true), (1, false)])
      (walkML (initML T3857) [(0, true), (1, false)]) 3 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)]) 6
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, false)]) 0 false pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨ok_12, trivial⟩⟩)
private lemma ok_16 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)]) 11
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, false), (1, false), (0, false), (9, true)]) 6 false pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_15, ⟨trivial, ⟨trivial, ok_14⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_22 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)]) 26
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true), (6, false), (7, false), (2, true), (2, true), (2, true), (4, false), (4, false), (5, false), (7, false), (7, false), (8, true), (9, true), (9, true), (0, true), (8, true)]) 1 true pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_21, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_23 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)]) 11
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true), (5, true), (1, false), (0, false), (3, true)]) 6 false pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_19⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ok_20⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, ok_22⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩)
private lemma ok_26 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)]) 7
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false), (6, true), (8, true), (9, true)]) 5 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨⟨trivial, ⟨ok_23, trivial⟩⟩, ok_24⟩, ok_25⟩)
private lemma ok_28 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, false)]) 6 false pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨⟨ok_10, trivial⟩, ok_11⟩, trivial⟩)
private lemma ok_31 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (0, true)]) 5
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true), (4, true), (0, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true), (4, true), (0, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true), (4, true), (0, true)]) 6 true pcut_31.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_31 non_31 ⟨trivial, ⟨⟨⟨ok_30, trivial⟩, trivial⟩, trivial⟩⟩)
private lemma ok_33 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3857 T3857) [(0, true), (1, true), (3, true)])
      (walkML (initML H3857) [(0, true), (1, true), (3, true)])
      (walkML (initML T3857) [(0, true), (1, true), (3, true)]) 4 false pcut_33.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_33 non_33 ⟨ok_28, ⟨⟨ok_13, trivial⟩, ⟨ok_27, ⟨⟨⟨⟨trivial, ⟨ok_16, trivial⟩⟩, ok_17⟩, ok_18⟩, ok_26⟩⟩⟩⟩)
private lemma ok_34 :
    checkChild allOrds_3857 faces_3857 (walkB rootBox []) 0
      (walkP (mulMask 10 H3857 T3857) [])
      (walkML (initML H3857) [])
      (walkML (initML T3857) []) 0 true pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨⟨ok_9, ⟨⟨trivial, ok_6⟩, ok_8⟩⟩, ⟨trivial, ⟨ok_33, ⟨ok_32, ⟨⟨trivial, ok_29⟩, ok_31⟩⟩⟩⟩⟩)
private lemma ok_root :
    checkSWAR H3857 T3857 allOrds_3857 faces_3857 pcut_35.toTree = true :=
  checkSWAR_of_cut pcut_35 non_35 ⟨⟨trivial, ⟨trivial, ok_4⟩⟩, ok_34⟩

theorem t3857_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3857) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3857) (ord9Steps := ord9_3857)
    (faces := faces_3857) (tr := pcut_35.toTree) ht hr hn h11 hp
  · intro q
    rw [H3857_eq, T3857_eq]
    exact hdom_3857 q
  · exact hord9_3857
  · rw [H3857_eq, T3857_eq]
    exact hfaces_3857
  · rw [H3857_eq, T3857_eq, allOrds_3857_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3857
