import ElevenMask

/-! Analytic SWAR certificate #7 (`G11`, `code = 35`):
    92 leaves, 233 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR07
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 11
def codeVal : ℕ := 35
def mVec : Fin 7 → ℕ := ![0, 14, 232, 232, 14, 232, 232]
def siVal : Fin 11 := 6
def sjVal : Fin 11 := 10
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 2), (0, 3), (0, 8), (1, 3), (1, 7), (2, 3), (4, 3), (4, 5), (5, 3), (7, 3), (8, 3), (9, 3), (9, 5), (9, 8)]

def tipsList : List (Idx × Idx × Bool) := [(0, 1, false)]

def directOrdSteps : List OrdStep := [
  { si := 3, sj := 9, u := 0, l := 2, h1 := true, t1 := false, P := (.wire 8 8 3 81 416 416 594) },
  { si := 1, sj := 4, u := 0, l := 3, h1 := true, t1 := false, P := (.wire 1 1 14 52 208 546 968) },
  { si := 4, sj := 10, u := 0, l := 8, h1 := true, t1 := false, P := (.merge 0 8 (.wire 3 17 18 100 100 648 648) (.wire 2 2 136 136 304 100 784) (.wire 0 0 0 0 0 0 0) (.wire 3 17 18 100 100 648 648) (.wire 3 18 33 640 640 28 44)) },
  { si := 0, sj := 9, u := 1, l := 3, h1 := true, t1 := false, P := (.wire 2 2 100 137 416 769 604) },
  { si := 3, sj := 4, u := 1, l := 7, h1 := true, t1 := false, P := (.wire 8 8 3 52 52 386 897) },
  { si := 0, sj := 9, u := 2, l := 3, h1 := false, t1 := true, P := (.merge 5 7 (.wire 32 32 3 28 76 769 594) (.wire 3 12 12 384 384 577 594) (.wire 8 8 129 257 384 86 86) (.wire 1 1 288 288 28 76 594) (.wire 8 8 3 257 288 100 594)) },
  { si := 2, sj := 6, u := 4, l := 3, h1 := false, t1 := true, P := (.wire 4 4 3 224 224 538 777) },
  { si := 2, sj := 6, u := 4, l := 5, h1 := true, t1 := false, P := (.merge 4 7 (.wire 4 4 3 3 24 328 336) (.wire 4 4 3 72 72 642 897) (.wire 4 4 8 8 3 897 738) (.wire 4 4 3 24 72 769 626) (.wire 4 4 3 320 88 769 538)) },
  { si := 4, sj := 10, u := 5, l := 3, h1 := true, t1 := false, P := (.merge 2 6 (.wire 4 4 3 18 416 680 785) (.wire 16 16 3 3 96 96 648) (.wire 32 32 3 72 72 18 785) (.wire 3 12 18 36 416 648 785) (.wire 32 32 3 3 20 20 904)) },
  { si := 1, sj := 4, u := 7, l := 3, h1 := false, t1 := true, P := (.merge 2 4 (.wire 4 4 3 200 328 546 897) (.wire 2 2 48 48 200 328 897) (.wire 8 8 3 34 48 208 897) (.wire 3 36 36 72 72 642 897) (.wire 8 8 6 34 36 449 449)) },
  { si := 2, sj := 6, u := 8, l := 3, h1 := false, t1 := true, P := (.merge 3 9 (.wire 4 4 8 8 3 3 480) (.wire 0 0 0 0 0 0 0) (.wire 4 4 3 96 96 530 769) (.wire 4 4 3 26 104 385 480) (.wire 4 4 8 8 3 3 480)) },
  { si := 2, sj := 6, u := 9, l := 3, h1 := false, t1 := true, P := (.wire 4 4 3 224 224 538 777) },
  { si := 7, sj := 8, u := 9, l := 5, h1 := true, t1 := false, P := (.merge 6 8 (.wire 128 128 3 3 72 28 84) (.wire 128 128 3 12 264 530 805) (.wire 128 128 3 20 268 530 777) (.wire 128 128 3 12 12 577 594) (.wire 8 8 128 128 3 594 613)) },
  { si := 4, sj := 10, u := 9, l := 8, h1 := true, t1 := false, P := (.merge 4 8 (.wire 3 17 18 100 100 648 648) (.wire 2 2 12 100 769 648 417) (.wire 0 0 0 0 0 0 0) (.wire 3 17 18 136 136 100 100) (.wire 3 3 160 544 640 28 28)) }
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
lemma directOrds_ok : directOrdSteps.all (checkOrdStep (mkCodeCtx gIdx codeVal) mVec) = true := rfl

private lemma checkTree_split_ok {ords : List (Idx × Idx)} {tips : List (Idx × Idx × Bool)}
    {B : ElevenSWAR.DBox} {P : ℕ} {k : Idx} {L R : SWARTree}
    (hL : checkTree ords tips (boxHalf B k false) (splitHalf (getAx k.val) false P) L = true)
    (hR : checkTree ords tips (boxHalf B k true) (splitHalf (getAx k.val) true P) R = true) :
    checkTree ords tips B P (.split k L R) = true := by
  cases L <;> cases R <;> simp only [checkTree] at hL hR ⊢ <;> simp [hL, hR]

private lemma checkTree_pruneOrd_irrel {ords : List (Idx × Idx)} {tips : List (Idx × Idx × Bool)}
    {B : ElevenSWAR.DBox} (P : ℕ) {u l : Idx}
    (h : checkTree ords tips B 0 (.pruneOrd u l) = true) :
    checkTree ords tips B P (.pruneOrd u l) = true := h

private lemma checkTree_pruneTip_irrel {ords : List (Idx × Idx)} {tips : List (Idx × Idx × Bool)}
    {B : ElevenSWAR.DBox} (P : ℕ) {i0 i1 : Idx} {isF1 : Bool}
    (h : checkTree ords tips B 0 (.pruneTip i0 i1 isF1) = true) :
    checkTree ords tips B P (.pruneTip i0 i1 isF1) = true := h

private abbrev rootP : ℕ :=
  mulMask 10 (syncPair (mkCodeCtx gIdx codeVal) mVec siVal sjVal si_lt_sj).1
    (syncPair (mkCodeCtx gIdx codeVal) mVec siVal sjVal si_lt_sj).2

private def tree_rootLLL : SWARTree :=
  (.split 2
    (.split 4
      (.split 5
        (.split 7
          (.split 8
            (.split 9
              (.leaf 1)
              (.pruneOrd 9 3))
            (.pruneOrd 8 3))
          (.pruneOrd 7 3))
        (.pruneOrd 5 3))
      (.pruneOrd 4 3))
    (.pruneOrd 2 3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))) tree_rootLLL = true := rfl

private def tree_rootLLRL : SWARTree :=
  (.split 4
    (.split 6
      (.split 8
        (.split 9
          (.split 5
            (.leaf 135)
            (.split 7
              (.leaf 7)
              (.leaf 6)))
          (.pruneOrd 9 8))
        (.split 5
          (.split 9
            (.split 7
              (.leaf 1)
              (.leaf 1))
            (.pruneOrd 9 5))
          (.split 9
            (.leaf 511)
            (.split 1
              (.leaf 0)
              (.split 3
                (.split 5
                  (.split 8
                    (.split 9
                      (.leaf 0)
                      (.pruneOrd 9 3))
                    (.pruneOrd 8 3))
                  (.pruneOrd 5 3))
                (.split 5
                  (.split 9
                    (.leaf 8)
                    (.pruneOrd 9 5))
                  (.leaf 256)))))))
      (.split 5
        (.split 9
          (.split 7
            (.leaf 1)
            (.leaf 1))
          (.pruneOrd 9 5))
        (.split 7
          (.leaf 775)
          (.leaf 4))))
    (.split 5
      (.pruneOrd 4 5)
      (.split 6
        (.split 8
          (.split 9
            (.split 7
              (.leaf 8)
              (.leaf 41))
            (.pruneOrd 9 8))
          (.split 9
            (.leaf 139)
            (.leaf 15)))
        (.split 8
          (.split 9
            (.split 7
              (.leaf 8)
              (.leaf 41))
            (.pruneOrd 9 8))
          (.leaf 9)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 true) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 3) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))) tree_rootLLRL = true := rfl

private def tree_rootLLRRL : SWARTree :=
  (.split 5
    (.split 4
      (.split 9
        (.split 8
          (.split 0
            (.split 1
              (.split 5
                (.split 4
                  (.split 9
                    (.leaf 4)
                    (.pruneOrd 9 5))
                  (.pruneOrd 4 5))
                (.leaf 324))
              (.split 5
                (.split 4
                  (.split 9
                    (.leaf 15)
                    (.pruneOrd 9 5))
                  (.pruneOrd 4 5))
                (.split 6
                  (.leaf 2)
                  (.leaf 326))))
            (.split 8
              (.pruneOrd 0 8)
              (.split 1
                (.split 5
                  (.split 4
                    (.split 9
                      (.leaf 143)
                      (.pruneOrd 9 5))
                    (.pruneOrd 4 5))
                  (.leaf 239))
                (.split 5
                  (.split 4
                    (.split 9
                      (.leaf 143)
                      (.pruneOrd 9 5))
                    (.pruneOrd 4 5))
                  (.split 6
                    (.leaf 1)
                    (.leaf 143))))))
          (.split 7
            (.split 0
              (.leaf 14)
              (.leaf 15))
            (.split 0
              (.split 1
                (.leaf 12)
                (.split 2
                  (.leaf 10)
                  (.split 3
                    (.pruneOrd 2 3)
                    (.leaf 0))))
              (.split 1
                (.split 2
                  (.leaf 9)
                  (.split 3
                    (.pruneOrd 2 3)
                    (.leaf 0)))
                (.leaf 175)))))
        (.pruneOrd 9 5))
      (.pruneOrd 4 5))
    (.split 8
      (.split 9
        (.split 0
          (.split 1
            (.leaf 212)
            (.leaf 230))
          (.split 8
            (.pruneOrd 0 8)
            (.split 1
              (.leaf 255)
              (.leaf 239))))
        (.pruneOrd 9 8))
      (.split 9
        (.split 1
          (.leaf 205)
          (.split 2
            (.split 3
              (.split 5
                (.split 8
                  (.leaf 197)
                  (.pruneOrd 8 3))
                (.pruneOrd 5 3))
              (.leaf 485))
            (.split 3
              (.pruneOrd 2 3)
              (.leaf 65))))
        (.split 1
          (.split 2
            (.leaf 8)
            (.split 3
              (.pruneOrd 2 3)
              (.leaf 0)))
          (.split 2
            (.split 3
              (.split 5
                (.split 8
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 3))
                  (.pruneOrd 8 3))
                (.pruneOrd 5 3))
              (.split 5
                (.split 9
                  (.leaf 300)
                  (.pruneOrd 9 5))
                (.split 8
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 8))
                  (.leaf 0))))
            (.split 3
              (.pruneOrd 2 3)
              (.split 5
                (.split 9
                  (.leaf 32)
                  (.pruneOrd 9 5))
                (.leaf 256))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 true) 2 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 2) true (splitHalf (getAx 3) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRRL = true := rfl

private def tree_rootLLRRR : SWARTree :=
  (.split 8
    (.split 9
      (.split 5
        (.split 4
          (.split 0
            (.split 1
              (.leaf 36)
              (.leaf 38))
            (.split 8
              (.pruneOrd 0 8)
              (.leaf 175)))
          (.pruneOrd 4 5))
        (.leaf 159))
      (.pruneOrd 9 8))
    (.split 7
      (.split 0
        (.leaf 559)
        (.leaf 46))
      (.split 5
        (.split 4
          (.split 9
            (.split 0
              (.split 1
                (.leaf 12)
                (.split 2
                  (.leaf 10)
                  (.split 3
                    (.pruneOrd 2 3)
                    (.leaf 0))))
              (.split 1
                (.split 2
                  (.leaf 9)
                  (.split 3
                    (.pruneOrd 2 3)
                    (.leaf 0)))
                (.leaf 143)))
            (.pruneOrd 9 5))
          (.pruneOrd 4 5))
        (.leaf 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 true) 2 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 2) true (splitHalf (getAx 3) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRRR = true := rfl

private def tree_rootLLRR : SWARTree := .split 6 tree_rootLLRRL tree_rootLLRRR

private lemma ok_rootLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 true) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 3) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))) tree_rootLLRR = true := by
  unfold tree_rootLLRR; exact checkTree_split_ok ok_rootLLRRL ok_rootLLRRR

private def tree_rootLLR : SWARTree := .split 2 tree_rootLLRL tree_rootLLRR

private lemma ok_rootLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))) tree_rootLLR = true := by
  unfold tree_rootLLR; exact checkTree_split_ok ok_rootLLRL ok_rootLLRR

private def tree_rootLL : SWARTree := .split 3 tree_rootLLL tree_rootLLR

private lemma ok_rootLL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 false) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))) tree_rootLL = true := by
  unfold tree_rootLL; exact checkTree_split_ok ok_rootLLL ok_rootLLR

private def tree_rootLR : SWARTree :=
  (.split 0
    (.split 2
      (.pruneOrd 0 2)
      (.split 3
        (.pruneOrd 0 3)
        (.split 8
          (.pruneOrd 0 8)
          (.split 5
            (.split 4
              (.split 9
                (.split 6
                  (.split 7
                    (.leaf 4)
                    (.leaf 142))
                  (.split 7
                    (.leaf 4)
                    (.leaf 140)))
                (.pruneOrd 9 5))
              (.pruneOrd 4 5))
            (.split 6
              (.leaf 238)
              (.leaf 142))))))
    (.pruneTip 0 1 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 false) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 1) false (rootP))) tree_rootLR = true := rfl

private def tree_rootL : SWARTree := .split 0 tree_rootLL tree_rootLR

private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 1 false) (splitHalf (getAx 1) false (rootP)) tree_rootL = true := by
  unfold tree_rootL; exact checkTree_split_ok ok_rootLL ok_rootLR

private def tree_rootR : SWARTree :=
  (.split 1
    (.split 3
      (.pruneOrd 1 3)
      (.split 7
        (.pruneOrd 1 7)
        (.split 6
          (.split 5
            (.split 4
              (.split 9
                (.split 0
                  (.split 8
                    (.split 0
                      (.split 5
                        (.split 4
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 5))
                          (.pruneOrd 4 5))
                        (.leaf 65))
                      (.split 8
                        (.pruneOrd 0 8)
                        (.leaf 97)))
                    (.split 2
                      (.leaf 0)
                      (.leaf 141)))
                  (.split 0
                    (.split 0
                      (.split 1
                        (.split 2
                          (.pruneOrd 0 2)
                          (.split 8
                            (.pruneOrd 0 8)
                            (.leaf 0)))
                        (.pruneTip 0 1 false))
                      (.pruneTip 0 1 false))
                    (.pruneTip 0 1 false)))
                (.pruneOrd 9 5))
              (.pruneOrd 4 5))
            (.split 2
              (.split 0
                (.split 8
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 8))
                  (.leaf 32))
                (.pruneOrd 0 2))
              (.split 8
                (.split 0
                  (.split 9
                    (.leaf 65)
                    (.pruneOrd 9 8))
                  (.pruneOrd 0 8))
                (.split 9
                  (.leaf 1)
                  (.leaf 69)))))
          (.split 0
            (.split 5
              (.split 4
                (.split 9
                  (.split 8
                    (.leaf 33)
                    (.split 2
                      (.leaf 0)
                      (.leaf 140)))
                  (.pruneOrd 9 5))
                (.pruneOrd 4 5))
              (.split 8
                (.split 9
                  (.leaf 5)
                  (.pruneOrd 9 8))
                (.leaf 4)))
            (.split 0
              (.split 0
                (.split 1
                  (.split 2
                    (.pruneOrd 0 2)
                    (.split 8
                      (.pruneOrd 0 8)
                      (.leaf 0)))
                  (.pruneTip 0 1 false))
                (.pruneTip 0 1 false))
              (.pruneTip 0 1 false))))))
    (.pruneTip 0 1 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootR : checkTree ordsList tipsList (boxHalf (rootBox) 1 true) (splitHalf (getAx 1) true (rootP)) tree_rootR = true := rfl

private def tree_root : SWARTree := .split 1 tree_rootL tree_rootR

private lemma ok_root : checkTree ordsList tipsList (rootBox) (rootP) tree_root = true := by
  unfold tree_root; exact checkTree_split_ok ok_rootL ok_rootR

def swarTree : SWARTree := tree_root

lemma swar_ok : checkSWAR (syncPair (mkCodeCtx gIdx codeVal) mVec siVal sjVal si_lt_sj).1
    (syncPair (mkCodeCtx gIdx codeVal) mVec siVal sjVal si_lt_sj).2
    ordsList tipsList swarTree = true := by
  unfold checkSWAR swarTree; exact ok_root

noncomputable section

theorem analytic_false {p : Bias} {t : Tab} {w : ℝ} {flip : Bool}
    (S : ElevenSpec p t w gIdx codeVal mVec flip)
    (htips : ∀ tp ∈ tipsList, drop11 sjVal tp.1 ≠ siVal ∧ drop11 sjVal tp.2.1 ≠ siVal ∧
      TipCond (fun k => (qEff flip S.F (drop11 sjVal k) : ℝ)) tp.1 tp.2.1 tp.2.2) : False := by
  have hdir : ∀ st ∈ directOrdSteps, (qEff flip S.F st.u : ℝ) ≤ (qEff flip S.F st.l : ℝ) := fun st hst =>
    (ElevenMask.checkOrdStep_sound S (List.all_eq_true.mp directOrds_ok st hst)).le
  have hd_0_2 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_0_3 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_0_8 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 8 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_1_3 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_1_7 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_2_3 : (qEff flip S.F 2 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_4_3 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_4_5 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 5 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_5_3 : (qEff flip S.F 5 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_7_3 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_8_3 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  have hd_9_3 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[11]'(by decide)) (List.getElem_mem _)
  have hd_9_5 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 5 : ℝ) :=
    hdir (directOrdSteps[12]'(by decide)) (List.getElem_mem _)
  have hd_9_8 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 8 : ℝ) :=
    hdir (directOrdSteps[13]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_0_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_0_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 8 : ℝ)
    exact hd_0_8
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_1_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_1_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 2 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_2_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_4_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 5 : ℝ)
    exact hd_4_5
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 5 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_5_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_7_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_8_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_9_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 5 : ℝ)
    exact hd_9_5
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 8 : ℝ)
    exact hd_9_8

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR07
