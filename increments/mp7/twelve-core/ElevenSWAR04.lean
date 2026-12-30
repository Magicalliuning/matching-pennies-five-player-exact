import ElevenMask

/-! Analytic SWAR certificate #4 (`G2`, `code = 65583`):
    30 leaves, 49 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR04
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 2
def codeVal : ℕ := 65583
def mVec : Fin 7 → ℕ := ![232, 0, 0, 232, 2, 2, 8]
def siVal : Fin 11 := 4
def sjVal : Fin 11 := 5
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (1, 2), (1, 8), (1, 9), (3, 0), (5, 0), (6, 0), (7, 2), (7, 8), (7, 9)]

def tipsList : List (Idx × Idx × Bool) := []

def directOrdSteps : List OrdStep := [
  { si := 8, sj := 10, u := 0, l := 1, h1 := true, t1 := false, P := (.wire 256 256 7 56 200 531 676) },
  { si := 1, sj := 10, u := 0, l := 8, h1 := true, t1 := false, P := (.wire 2 2 56 200 769 325 676) },
  { si := 1, sj := 2, u := 0, l := 10, h1 := true, t1 := false, P := (.merge 7 9 (.wire 2 2 128 128 28 100 337) (.wire 2 2 32 32 257 257 28) (.wire 1 1 2 2 768 768 28) (.wire 2 2 129 257 384 28 28) (.wire 2 2 160 28 100 385 337)) },
  { si := 0, sj := 9, u := 1, l := 2, h1 := true, t1 := false, P := (.merge 1 2 (.wire 1 1 2 2 56 56 832) (.wire 1 1 16 16 160 160 832) (.wire 1 1 512 512 56 200 180) (.wire 1 1 514 514 56 176 200) (.wire 1 1 18 56 162 200 832)) },
  { si := 0, sj := 2, u := 1, l := 9, h1 := true, t1 := false, P := (.merge 1 9 (.wire 1 1 2 2 28 100 504) (.wire 1 1 8 8 80 80 640) (.wire 1 1 512 512 28 100 504) (.wire 0 0 0 0 0 0 0) (.wire 1 1 10 130 160 28 100)) },
  { si := 0, sj := 8, u := 1, l := 10, h1 := true, t1 := false, P := (.wire 1 1 56 200 518 530 420) },
  { si := 1, sj := 4, u := 3, l := 0, h1 := false, t1 := true, P := (.merge 3 5 (.wire 2 2 72 261 641 648 340) (.wire 2 2 96 261 641 672 340) (.wire 2 2 5 5 160 160 336) (.wire 2 2 640 640 261 77 344) (.wire 0 0 0 0 0 0 0)) },
  { si := 1, sj := 4, u := 6, l := 0, h1 := true, t1 := false, P := (.merge 0 7 (.wire 1 1 2 2 104 292 340) (.wire 2 2 640 640 104 292 332) (.wire 2 2 160 36 384 84 336) (.wire 2 2 32 32 257 85 340) (.wire 2 2 512 512 288 104 336)) },
  { si := 2, sj := 5, u := 7, l := 0, h1 := false, t1 := true, P := (.merge 0 8 (.wire 1 1 28 70 530 672 232) (.wire 4 4 384 514 514 360 232) (.wire 0 0 0 0 0 0 0) (.wire 1 1 640 640 28 70 122) (.wire 5 68 129 160 104 530 530)) },
  { si := 0, sj := 9, u := 8, l := 2, h1 := true, t1 := false, P := (.merge 1 2 (.wire 1 1 18 18 200 832 928) (.wire 1 1 16 16 768 768 200) (.wire 1 1 512 512 56 200 228) (.wire 1 1 56 200 224 530 770) (.wire 1 1 18 18 200 832 928)) },
  { si := 0, sj := 2, u := 8, l := 9, h1 := true, t1 := false, P := (.merge 1 3 (.wire 1 1 2 2 100 672 720) (.wire 1 1 8 8 100 672 720) (.wire 1 1 512 512 28 100 496) (.wire 1 1 20 514 514 100 496) (.wire 0 0 0 0 0 0 0)) },
  { si := 0, sj := 1, u := 8, l := 10, h1 := true, t1 := false, P := (.wire 1 1 28 100 672 896 338) }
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

private def tree_root : SWARTree :=
  (.split 0
    (.split 3
      (.split 5
        (.split 6
          (.split 2
            (.split 1
              (.split 7
                (.split 4
                  (.split 8
                    (.leaf 2)
                    (.leaf 263))
                  (.split 8
                    (.leaf 0)
                    (.leaf 258)))
                (.pruneOrd 7 2))
              (.pruneOrd 1 2))
            (.split 1
              (.split 4
                (.split 8
                  (.split 7
                    (.split 0
                      (.split 3
                        (.split 5
                          (.split 6
                            (.leaf 0)
                            (.pruneOrd 6 0))
                          (.pruneOrd 5 0))
                        (.pruneOrd 3 0))
                      (.split 1
                        (.pruneOrd 0 1)
                        (.split 7
                          (.pruneOrd 0 7)
                          (.split 8
                            (.pruneOrd 0 8)
                            (.leaf 0)))))
                    (.pruneOrd 7 8))
                  (.split 7
                    (.split 9
                      (.leaf 0)
                      (.split 2
                        (.split 4
                          (.leaf 4)
                          (.split 5
                            (.leaf 0)
                            (.split 0
                              (.pruneOrd 5 0)
                              (.split 1
                                (.pruneOrd 0 1)
                                (.split 7
                                  (.pruneOrd 0 7)
                                  (.leaf 0))))))
                        (.leaf 259)))
                    (.split 9
                      (.pruneOrd 7 9)
                      (.split 2
                        (.split 7
                          (.leaf 772)
                          (.pruneOrd 7 2))
                        (.split 3
                          (.leaf 0)
                          (.split 0
                            (.pruneOrd 3 0)
                            (.split 1
                              (.pruneOrd 0 1)
                              (.leaf 0))))))))
                (.split 9
                  (.split 7
                    (.leaf 0)
                    (.pruneOrd 7 9))
                  (.split 7
                    (.split 8
                      (.split 2
                        (.leaf 42)
                        (.leaf 169))
                      (.split 2
                        (.split 5
                          (.leaf 0)
                          (.split 0
                            (.pruneOrd 5 0)
                            (.split 1
                              (.pruneOrd 0 1)
                              (.split 7
                                (.pruneOrd 0 7)
                                (.leaf 0)))))
                        (.leaf 256)))
                    (.split 8
                      (.pruneOrd 7 8)
                      (.leaf 0)))))
              (.split 8
                (.pruneOrd 1 8)
                (.split 9
                  (.pruneOrd 1 9)
                  (.split 7
                    (.split 1
                      (.split 2
                        (.leaf 799)
                        (.leaf 283))
                      (.split 2
                        (.pruneOrd 1 2)
                        (.split 8
                          (.pruneOrd 1 8)
                          (.split 9
                            (.pruneOrd 1 9)
                            (.leaf 0)))))
                    (.split 1
                      (.split 2
                        (.split 7
                          (.split 3
                            (.leaf 29)
                            (.split 0
                              (.pruneOrd 3 0)
                              (.leaf 16)))
                          (.pruneOrd 7 2))
                        (.split 3
                          (.leaf 25)
                          (.split 0
                            (.pruneOrd 3 0)
                            (.leaf 0))))
                      (.split 2
                        (.pruneOrd 1 2)
                        (.split 8
                          (.pruneOrd 1 8)
                          (.split 9
                            (.pruneOrd 1 9)
                            (.leaf 0))))))))))
          (.pruneOrd 6 0))
        (.pruneOrd 5 0))
      (.pruneOrd 3 0))
    (.split 1
      (.pruneOrd 0 1)
      (.split 2
        (.pruneOrd 0 2)
        (.split 7
          (.pruneOrd 0 7)
          (.split 8
            (.pruneOrd 0 8)
            (.split 9
              (.pruneOrd 0 9)
              (.leaf 127)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_root : checkTree ordsList tipsList (rootBox) (rootP) tree_root = true := rfl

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
  have hd_0_1 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_0_8 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 8 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_0_10 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_1_2 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_1_9 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 9 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_1_10 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_3_0 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_6_0 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_7_0 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_8_2 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_8_9 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  have hd_8_10 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[11]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_0_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_0_1.trans (hd_1_2)
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 8 : ℝ)
    exact hd_0_8
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 9 : ℝ)
    exact hd_0_1.trans (hd_1_9)
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_0_10
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_1_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 9 : ℝ)
    exact hd_1_9
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_1_10
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_3_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_6_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_7_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_8_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ)
    exact hd_8_9
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_8_10

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR04
