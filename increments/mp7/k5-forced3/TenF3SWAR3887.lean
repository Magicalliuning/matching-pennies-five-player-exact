import TenF3SWAR3887Common
import TenF3SWAR3887P0
import TenF3SWAR3887P1
import TenF3SWAR3887P2

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887

set_option exponentiation.threshold 1100
set_option maxRecDepth 20000

open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple t3887 assemble read)
open DenseFive (Pattern)
open TenSparse9 (Ord9Step checkOrd9)
open TenSWARCore (DBox rootBox boxHalf mulMask splitHalf getAx)
open TenSWARML (initML splitML getAx2)
open TenSWAR
open TenSWARSub

private lemma H3887_eq : assemble ten t3887.rows true = H3887 := by decide
private lemma T3887_eq : assemble ten t3887.rows false = T3887 := by decide

private lemma allOrds_3887_eq :
    symOrds_3887 ++ ord9_3887.map (fun s => (s.u, s.l)) = allOrds_3887 := rfl

private def σ13 : Fin 10 → Fin 10 := ![0, 3, 7, 1, 4, 8, 9, 2, 5, 6]
private lemma hdom_3887 (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H3887) = Bundles.avg q (Bundles.ind ∘ read H3887) ∧
      Bundles.avg q' (Bundles.ind ∘ read T3887) = Bundles.avg q (Bundles.ind ∘ read T3887) ∧
      ∀ s ∈ symOrds_3887, (q' s.1 : ℝ) ≤ q' s.2 := by
  have h1 : checkSymPerm H3887 T3887 σ13 = true := by decide
  obtain ⟨q', hH, hT, ha, hb, _⟩ := sym_pair_le (a := 1) (b := 3) h1 (by decide) (by decide) q
  refine ⟨q', hH, hT, fun s hs => ?_⟩
  simp only [symOrds_3887, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  rw [ha, hb]; exact min_le_max

private lemma hord9_3887 : ord9_3887.all (checkOrd9 t3887) = true := by decide

private lemma hfaces_3887 : faces_3887.all (checkFaceSub H3887 T3887) = true := by decide

private lemma ok_5 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false)]) 11
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true), (2, true), (5, false)]) 4 false pcut_5.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_5 non_5 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_4⟩⟩⟩⟩⟩, trivial⟩)
private lemma ok_6 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true), (1, true), (3, true)]) 2 true pcut_6.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_6 non_6 ⟨⟨ok_5, trivial⟩, trivial⟩)
private lemma ok_7 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 7
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true), (1, true), (3, true)]) 1 true pcut_7.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_7 non_7 ⟨trivial, ⟨trivial, ok_6⟩⟩)
private lemma ok_8 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true), (0, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true), (0, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true), (0, true)]) 1 true pcut_8.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_8 non_8 ⟨trivial, ⟨⟨trivial, ok_3⟩, ok_7⟩⟩)
private lemma ok_9 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false), (0, true), (1, true), (3, true)]) 4
      (walkP (mulMask 10 H3887 T3887) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, false), (0, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, false), (0, true), (1, true), (3, true)]) 0 false pcut_9.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_9 non_9 ⟨trivial, ⟨trivial, ⟨ok_1, ⟨trivial, ⟨trivial, ok_0⟩⟩⟩⟩⟩)
private lemma ok_10 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, false)]) 1
      (walkP (mulMask 10 H3887 T3887) [(0, false)])
      (walkML (initML H3887) [(0, false)])
      (walkML (initML T3887) [(0, false)]) 0 true pcut_10.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_10 non_10 ⟨trivial, ⟨trivial, ⟨ok_9, ⟨⟨ok_2, trivial⟩, ok_8⟩⟩⟩⟩)
private lemma ok_14 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, false), (3, true), (1, true)]) 4
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, false), (3, true), (1, true)])
      (walkML (initML H3887) [(0, true), (1, false), (3, true), (1, true)])
      (walkML (initML T3887) [(0, true), (1, false), (3, true), (1, true)]) 3 true pcut_14.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_14 non_14 ⟨ok_13, trivial⟩)
private lemma ok_16 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false), (9, false)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false), (9, false)]) 3 true pcut_16.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_16 non_16 ⟨⟨⟨trivial, ⟨trivial, ok_15⟩⟩, trivial⟩, trivial⟩)
private lemma ok_20 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, false)]) 4
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, false)]) 9 true pcut_20.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_20 non_20 ⟨ok_19, ⟨trivial, ⟨ok_18, ⟨⟨ok_17, trivial⟩, trivial⟩⟩⟩⟩)
private lemma ok_25 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false)]) 14
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true), (6, false), (0, false), (8, false), (5, true), (9, false)]) 1 false pcut_25.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_25 non_25 ⟨trivial, ⟨trivial, ⟨⟨⟨ok_24, ⟨trivial, ⟨⟨ok_23, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, ok_22⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩, trivial⟩, trivial⟩⟩⟩)
private lemma ok_26 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true)]) 9
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true), (9, false), (6, true)]) 6 false pcut_26.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_26 non_26 ⟨⟨⟨trivial, ⟨⟨ok_25, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩)
private lemma ok_27 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true)]) 7
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false), (4, true)]) 9 false pcut_27.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_27 non_27 ⟨trivial, ⟨ok_26, trivial⟩⟩)
private lemma ok_28 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false)]) 6
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, false)]) 4 false pcut_28.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_28 non_28 ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ok_21⟩⟩⟩⟩, trivial⟩)
private lemma ok_34 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false)]) 19
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false), (0, false), (8, false), (9, false), (9, false), (7, false), (2, true), (1, false), (4, true), (9, false)]) 0 true pcut_34.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_34 non_34 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨⟨⟨ok_31, trivial⟩, trivial⟩, trivial⟩⟩⟩, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨ok_33, ⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨⟨ok_32, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩)
private lemma ok_35 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false)]) 10
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true), (5, true), (4, true), (6, true), (5, false), (6, false)]) 0 false pcut_35.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_35 non_35 ⟨⟨⟨⟨⟨trivial, ⟨⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨⟨ok_30, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩⟩⟩⟩, ok_34⟩, trivial⟩⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩)
private lemma ok_37 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true), (2, true), (3, true)]) 5
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true), (2, true), (3, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true), (2, true), (3, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true), (2, true), (3, true)]) 5 true pcut_37.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_37 non_37 ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, ⟨ok_29, trivial⟩⟩⟩, trivial⟩, ⟨⟨⟨ok_35, trivial⟩, ok_36⟩, trivial⟩⟩⟩)
private lemma ok_39 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true), (1, true), (3, true)]) 3
      (walkP (mulMask 10 H3887 T3887) [(0, true), (1, true), (3, true)])
      (walkML (initML H3887) [(0, true), (1, true), (3, true)])
      (walkML (initML T3887) [(0, true), (1, true), (3, true)]) 2 true pcut_39.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_39 non_39 ⟨ok_38, ⟨⟨ok_28, ⟨ok_27, trivial⟩⟩, ok_37⟩⟩)
private lemma ok_40 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox [(0, true)]) 1
      (walkP (mulMask 10 H3887 T3887) [(0, true)])
      (walkML (initML H3887) [(0, true)])
      (walkML (initML T3887) [(0, true)]) 1 false pcut_40.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_40 non_40 ⟨⟨trivial, ok_11⟩, ⟨trivial, ⟨⟨trivial, ok_12⟩, ok_14⟩⟩⟩)
private lemma ok_41 :
    checkChild allOrds_3887 faces_3887 (walkB rootBox []) 0
      (walkP (mulMask 10 H3887 T3887) [])
      (walkML (initML H3887) [])
      (walkML (initML T3887) []) 0 false pcut_41.toTree = true :=
  checkChild_split (checkTree_of_cut pcut_41 non_41 ⟨trivial, ok_10⟩)
private lemma ok_root :
    checkSWAR H3887 T3887 allOrds_3887 faces_3887 pcut_42.toTree = true :=
  checkSWAR_of_cut pcut_42 non_42 ⟨ok_41, ⟨ok_40, ⟨trivial, ⟨⟨⟨trivial, ok_16⟩, ok_20⟩, ok_39⟩⟩⟩⟩

theorem t3887_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten t3887) : False := by
  apply swar_sub_impossible (symOrds := symOrds_3887) (ord9Steps := ord9_3887)
    (faces := faces_3887) (tr := pcut_42.toTree) ht hr hn h11 hp
  · intro q
    rw [H3887_eq, T3887_eq]
    exact hdom_3887 q
  · exact hord9_3887
  · rw [H3887_eq, T3887_eq]
    exact hfaces_3887
  · rw [H3887_eq, T3887_eq, allOrds_3887_eq]
    exact ok_root

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenF3SWAR3887
