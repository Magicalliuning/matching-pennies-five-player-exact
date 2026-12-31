import TenF3SWAR3890Common
import TenF3SWAR3890P0
import TenF3SWAR3890P1

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3890 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3890_eq : assemble ten t3890.rows true = H3890 := by decide
private lemma T3890_eq : assemble ten t3890.rows false = T3890 := by decide

private lemma allOrds_3890_eq :
    symOrds_3890 ++ ord9_3890.map (fun s => (s.u, s.l)) = allOrds_3890 := rfl

private lemma hdom_3890 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3890) = Bundles.avg q (Bundles.ind ∘ read H3890) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3890) = Bundles.avg q (Bundles.ind ∘ read T3890) ∧
      ∀ s ∈ symOrds_3890, (q' s.1 : ℝ) ≤ q' s.2 :=
  ⟨q, rfl, rfl, fun _ h => by cases h⟩

private lemma hord9_3890 : ord9_3890.all (checkOrd9 t3890) = true := by decide

private lemma hfaces_3890 : faces_3890.all (checkFaceSub H3890 T3890) = true := by decide

private lemma ok_2 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, false)]) 2
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, false)])
      (walkML (initML H3890) [(0, true), (1, false)])
      (walkML (initML T3890) [(0, true), (1, false)]) 3 true pcut_2.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_2 non_2 ⟨⟨trivial, ok_1⟩, trivial⟩)
private lemma ok_6 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false)]) 6
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false), (9, false), (7, false)]) 6 false pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_5⟩⟩⟩⟩)
private lemma ok_8 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, false)]) 4
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, false)]) 9 false pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨⟨ok_6, trivial⟩, trivial⟩)
private lemma ok_12 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)]) 15
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false), (6, true), (4, true), (9, false), (5, true), (7, false), (0, false), (9, false)]) 6 false pcut_12.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_12 non_12 ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_11, ⟨trivial, ⟨ok_10, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ok_9⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_13 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)]) 8
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, false), (3, true), (1, false)]) 6 true pcut_13.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_13 non_13 ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨ok_12, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩)
private lemma ok_20 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true)]) 17
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true), (6, false), (7, false), (9, false), (0, false), (5, false), (9, false), (1, false), (3, true)]) 4 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨ok_16, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, ⟨trivial, ⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_17, trivial⟩, trivial⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨ok_19, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_18, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_21 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)]) 9
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false), (5, true), (4, true), (6, true), (2, true)]) 6 false pcut_21.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_21 non_21 ⟨⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ok_20⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_23 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (7, false)]) 5
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true), (2, true), (7, false)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true), (2, true), (7, false)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true), (2, true), (7, false)]) 5 true pcut_23.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_23 non_23 ⟨trivial, ⟨ok_22, ⟨⟨ok_15, trivial⟩, ⟨ok_21, trivial⟩⟩⟩⟩)
private lemma ok_24 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true), (3, true)])
      (walkML (initML H3890) [(0, true), (1, true), (3, true)])
      (walkML (initML T3890) [(0, true), (1, true), (3, true)]) 2 true pcut_24.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_24 non_24 ⟨⟨⟨trivial, ⟨⟨trivial, ok_13⟩, ok_14⟩⟩, ok_23⟩, trivial⟩)
private lemma ok_25 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true), (1, true)]) 2
      (walkP (mulMask 10 H3890 T3890) [(0, true), (1, true)])
      (walkML (initML H3890) [(0, true), (1, true)])
      (walkML (initML T3890) [(0, true), (1, true)]) 3 true pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨⟨ok_8, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨ok_7, trivial⟩, trivial⟩⟩⟩⟩⟩, ok_24⟩)
private lemma ok_26 :
    checkChild allOrds_3890 faces_3890 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H3890 T3890) [(0, true)])
      (walkML (initML H3890) [(0, true)])
      (walkML (initML T3890) [(0, true)]) 1 true pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨ok_4, ⟨trivial, ⟨trivial, ok_3⟩⟩⟩, ok_25⟩)
private lemma ok_root :
    checkSWAR H3890 T3890 allOrds_3890 faces_3890 pcut_28.toTree = true :=
  checkSWAR_of_cut pcut_28 non_28 ⟨ok_27, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩, ok_2⟩, ok_26⟩⟩

theorem t3890_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3890) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3890) (ord9Steps := ord9_3890)
    (faces := faces_3890) (tr := pcut_28.toTree) ht hr hn h11 hp
  · intro q
    rw [H3890_eq, T3890_eq]
    exact hdom_3890 q
  · exact hord9_3890
  · rw [H3890_eq, T3890_eq]
    exact hfaces_3890
  · rw [H3890_eq, T3890_eq, allOrds_3890_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3890
