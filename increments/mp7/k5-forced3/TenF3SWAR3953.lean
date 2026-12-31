import TenF3SWAR3953Common
import TenF3SWAR3953P0
import TenF3SWAR3953P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3953 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3953_eq : assemble ten t3953.rows true = H3953 := by decide
private lemma T3953_eq : assemble ten t3953.rows false = T3953 := by decide

private lemma allOrds_3953_eq :
    symOrds_3953 ++ ord9_3953.map (fun s => (s.u, s.l)) = allOrds_3953 := rfl

private lemma hdom_3953 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3953) = Bundles.avg q (Bundles.ind ∘ read H3953) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3953) = Bundles.avg q (Bundles.ind ∘ read T3953) ∧
      ∀ s ∈ symOrds_3953, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_3953 : ord9_3953.all (checkOrd9 t3953) = true := by decide

private lemma hfaces_3953 : faces_3953.all (checkFaceSub H3953 T3953) = true := by decide

private lemma ok_1 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 8
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T3953) [(0, true), (1, false), (3, false), (1, true), (3, true), (0, true), (1, true), (3, true)]) 0 true pcut_1.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_1 non_1 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩)
private lemma ok_5 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, false)])
      (walkML (initML H3953) [(0, true), (1, false)])
      (walkML (initML T3953) [(0, true), (1, false)]) 3 false pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨trivial, ⟨trivial, ⟨trivial, ⟨ok_3, ⟨ok_2, ⟨trivial, ok_1⟩⟩⟩⟩⟩⟩)
private lemma ok_7 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, false), (2, true), (0, true)]) 5
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, false), (2, true), (0, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, false), (2, true), (0, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, false), (2, true), (0, true)]) 1 false pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ⟨⟨trivial, ok_6⟩, trivial⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true)]) 19
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, false), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, true), (7, false), (8, true), (9, true)]) 1 false pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_9⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_14 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)]) 19
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true), (5, true), (8, true), (9, true), (0, false), (6, false), (2, true), (3, true), (4, false), (5, false), (7, false), (8, true), (9, true)]) 1 false pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨ok_12, trivial⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ok_13⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩⟩)
private lemma ok_16 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true)]) 7
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false), (6, true), (7, false), (2, true)]) 5 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨ok_14, trivial⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩, trivial⟩, ok_15⟩⟩⟩)
private lemma ok_17 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, false)]) 4
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, false)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, false)]) 6 true pcut_17.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_17 non_17 ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_10, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩⟩, trivial⟩, ok_11⟩⟩⟩, ok_16⟩⟩, trivial⟩)
private lemma ok_20 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true), (6, true)]) 5
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true), (6, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true), (6, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true), (6, true)]) 9 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨ok_19, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩⟩)
private lemma ok_21 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true), (4, true)]) 4
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true), (4, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true), (4, true)]) 6 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨trivial, ⟨trivial, ok_18⟩⟩)
private lemma ok_22 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true), (3, true)])
      (walkML (initML H3953) [(0, true), (1, true), (3, true)])
      (walkML (initML T3953) [(0, true), (1, true), (3, true)]) 4 false pcut_22.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_22 non_22 ⟨⟨⟨trivial, ok_8⟩, trivial⟩, ok_17⟩)
private lemma ok_23 :
    checkChild allOrds_3953 faces_3953 (walkB rootBox [(0, true), (1, true)]) 2
      (walkP (mulMask 10 H3953 T3953) [(0, true), (1, true)])
      (walkML (initML H3953) [(0, true), (1, true)])
      (walkML (initML T3953) [(0, true), (1, true)]) 3 false pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨trivial, ⟨ok_7, trivial⟩⟩⟩)
private lemma ok_root :
    checkSWAR H3953 T3953 allOrds_3953 faces_3953 pcut_25.toTree = true :=
  checkSWAR_of_cut pcut_25 non_25 ⟨ok_24, ⟨⟨ok_5, ⟨ok_4, trivial⟩⟩, ⟨ok_23, ⟨ok_22, ⟨ok_21, ⟨trivial, ok_20⟩⟩⟩⟩⟩⟩

theorem t3953_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3953) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3953) (ord9Steps := ord9_3953)
    (faces := faces_3953) (tr := pcut_25.toTree) ht hr hn h11 hp
  · intro q
    rw [H3953_eq, T3953_eq]
    exact hdom_3953 q
  · exact hord9_3953
  · rw [H3953_eq, T3953_eq]
    exact hfaces_3953
  · rw [H3953_eq, T3953_eq, allOrds_3953_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3953
