import ElevenMask

/-! Analytic SWAR certificate #11 (`G21`, `code = 364`):
    126 leaves, 295 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR11
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 21
def codeVal : ℕ := 364
def mVec : Fin 7 → ℕ := ![1, 1, 1, 14, 14, 232, 254]
def siVal : Fin 11 := 7
def sjVal : Fin 11 := 9
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(6, 5), (8, 3)]

def tipsList : List (Idx × Idx × Bool) := [(0, 1, true), (2, 3, true), (4, 5, true)]

def directOrdSteps : List OrdStep := [
  { si := 3, sj := 10, u := 6, l := 5, h1 := false, t1 := true, P := (.wire 3 41 42 208 208 772 772) },
  { si := 5, sj := 10, u := 8, l := 3, h1 := false, t1 := true, P := (.wire 3 41 42 208 208 772 772) }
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

private def tree_rootL : SWARTree :=
  (.split 1
    (.pruneTip 0 1 true)
    (.split 2
      (.split 2
        (.pruneTip 2 3 true)
        (.split 4
          (.split 4
            (.pruneTip 4 5 true)
            (.split 8
              (.split 9
                (.leaf 321)
                (.split 6
                  (.leaf 65)
                  (.split 5
                    (.pruneOrd 6 5)
                    (.split 0
                      (.split 0
                        (.pruneTip 0 1 true)
                        (.split 0
                          (.pruneTip 0 1 true)
                          (.split 1
                            (.pruneTip 0 1 true)
                            (.leaf 0))))
                      (.leaf 65)))))
              (.split 3
                (.pruneOrd 8 3)
                (.split 6
                  (.split 9
                    (.leaf 65)
                    (.split 0
                      (.split 0
                        (.pruneTip 0 1 true)
                        (.split 0
                          (.pruneTip 0 1 true)
                          (.split 1
                            (.pruneTip 0 1 true)
                            (.leaf 0))))
                      (.leaf 257)))
                  (.split 5
                    (.pruneOrd 6 5)
                    (.split 0
                      (.split 0
                        (.pruneTip 0 1 true)
                        (.split 0
                          (.pruneTip 0 1 true)
                          (.split 1
                            (.pruneTip 0 1 true)
                            (.leaf 0))))
                      (.leaf 577)))))))
          (.split 8
            (.split 9
              (.leaf 353)
              (.split 6
                (.leaf 97)
                (.split 5
                  (.pruneOrd 6 5)
                  (.split 0
                    (.split 0
                      (.pruneTip 0 1 true)
                      (.split 0
                        (.pruneTip 0 1 true)
                        (.split 1
                          (.pruneTip 0 1 true)
                          (.leaf 0))))
                    (.leaf 65)))))
            (.split 3
              (.pruneOrd 8 3)
              (.split 0
                (.split 0
                  (.pruneTip 0 1 true)
                  (.split 0
                    (.pruneTip 0 1 true)
                    (.split 1
                      (.pruneTip 0 1 true)
                      (.leaf 48))))
                (.split 9
                  (.split 6
                    (.leaf 97)
                    (.split 5
                      (.pruneOrd 6 5)
                      (.leaf 65)))
                  (.leaf 369)))))))
      (.split 0
        (.split 0
          (.pruneTip 0 1 true)
          (.split 0
            (.pruneTip 0 1 true)
            (.split 1
              (.pruneTip 0 1 true)
              (.split 3
                (.split 3
                  (.pruneTip 2 3 true)
                  (.split 8
                    (.leaf 52)
                    (.pruneOrd 8 3)))
                (.split 4
                  (.split 4
                    (.pruneTip 4 5 true)
                    (.leaf 0))
                  (.leaf 60))))))
        (.split 3
          (.split 3
            (.pruneTip 2 3 true)
            (.split 8
              (.leaf 117)
              (.pruneOrd 8 3)))
          (.split 4
            (.split 4
              (.pruneTip 4 5 true)
              (.split 8
                (.split 9
                  (.leaf 320)
                  (.split 6
                    (.leaf 64)
                    (.split 5
                      (.pruneOrd 6 5)
                      (.leaf 65))))
                (.split 9
                  (.split 6
                    (.leaf 64)
                    (.split 5
                      (.pruneOrd 6 5)
                      (.leaf 65)))
                  (.leaf 321))))
            (.split 5
              (.split 5
                (.pruneTip 4 5 true)
                (.split 6
                  (.leaf 4)
                  (.pruneOrd 6 5)))
              (.split 8
                (.split 9
                  (.leaf 320)
                  (.split 6
                    (.leaf 64)
                    (.leaf 65)))
                (.split 9
                  (.split 6
                    (.leaf 64)
                    (.leaf 65))
                  (.leaf 321)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 1 false) (splitHalf (getAx 1) false (rootP)) tree_rootL = true := rfl

private def tree_rootRL : SWARTree :=
  (.split 0
    (.pruneTip 0 1 true)
    (.split 2
      (.split 2
        (.pruneTip 2 3 true)
        (.split 4
          (.split 4
            (.pruneTip 4 5 true)
            (.split 7
              (.split 9
                (.split 5
                  (.split 4
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 5
                        (.pruneTip 4 5 true)
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 5)))))
                  (.leaf 136))
                (.split 5
                  (.split 4
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 5
                        (.pruneTip 4 5 true)
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 5)))))
                  (.split 3
                    (.split 2
                      (.pruneTip 2 3 true)
                      (.split 3
                        (.pruneTip 2 3 true)
                        (.split 3
                          (.pruneTip 2 3 true)
                          (.split 8
                            (.leaf 0)
                            (.pruneOrd 8 3)))))
                    (.leaf 42))))
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.split 3
                  (.split 2
                    (.pruneTip 2 3 true)
                    (.split 3
                      (.pruneTip 2 3 true)
                      (.split 3
                        (.pruneTip 2 3 true)
                        (.split 8
                          (.leaf 0)
                          (.pruneOrd 8 3)))))
                  (.leaf 42)))))
          (.split 5
            (.split 5
              (.pruneTip 4 5 true)
              (.split 6
                (.split 7
                  (.leaf 64)
                  (.leaf 16))
                (.pruneOrd 6 5)))
            (.split 7
              (.split 9
                (.leaf 136)
                (.split 6
                  (.leaf 72)
                  (.split 3
                    (.split 2
                      (.pruneTip 2 3 true)
                      (.split 3
                        (.pruneTip 2 3 true)
                        (.split 3
                          (.pruneTip 2 3 true)
                          (.split 8
                            (.leaf 0)
                            (.pruneOrd 8 3)))))
                    (.leaf 58))))
              (.split 3
                (.split 2
                  (.pruneTip 2 3 true)
                  (.split 3
                    (.pruneTip 2 3 true)
                    (.split 3
                      (.pruneTip 2 3 true)
                      (.split 8
                        (.leaf 0)
                        (.pruneOrd 8 3)))))
                (.leaf 58))))))
      (.split 3
        (.split 3
          (.pruneTip 2 3 true)
          (.split 8
            (.split 4
              (.split 4
                (.pruneTip 4 5 true)
                (.split 7
                  (.leaf 128)
                  (.leaf 4)))
              (.split 7
                (.leaf 164)
                (.leaf 4)))
            (.pruneOrd 8 3)))
        (.split 4
          (.split 4
            (.pruneTip 4 5 true)
            (.split 7
              (.split 9
                (.leaf 160)
                (.split 8
                  (.leaf 164)
                  (.split 5
                    (.split 4
                      (.pruneTip 4 5 true)
                      (.split 5
                        (.pruneTip 4 5 true)
                        (.split 5
                          (.pruneTip 4 5 true)
                          (.split 6
                            (.leaf 0)
                            (.pruneOrd 6 5)))))
                    (.leaf 46))))
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.leaf 46))))
          (.split 5
            (.split 5
              (.pruneTip 4 5 true)
              (.split 6
                (.split 7
                  (.leaf 64)
                  (.leaf 16))
                (.pruneOrd 6 5)))
            (.split 9
              (.split 7
                (.leaf 128)
                (.leaf 42))
              (.split 8
                (.split 7
                  (.leaf 128)
                  (.leaf 14))
                (.split 7
                  (.split 6
                    (.leaf 64)
                    (.leaf 62))
                  (.leaf 62)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP))) tree_rootRL = true := rfl

private def tree_rootRRL : SWARTree :=
  (.split 2
    (.pruneTip 2 3 true)
    (.split 4
      (.split 4
        (.pruneTip 4 5 true)
        (.split 7
          (.split 9
            (.split 5
              (.split 4
                (.pruneTip 4 5 true)
                (.split 5
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 5)))))
              (.leaf 137))
            (.split 5
              (.split 4
                (.pruneTip 4 5 true)
                (.split 5
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 5)))))
              (.split 3
                (.split 2
                  (.pruneTip 2 3 true)
                  (.split 3
                    (.pruneTip 2 3 true)
                    (.split 3
                      (.pruneTip 2 3 true)
                      (.split 8
                        (.leaf 0)
                        (.pruneOrd 8 3)))))
                (.leaf 43))))
          (.split 8
            (.split 9
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.leaf 329))
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.split 6
                  (.leaf 73)
                  (.split 3
                    (.split 2
                      (.pruneTip 2 3 true)
                      (.split 3
                        (.pruneTip 2 3 true)
                        (.split 3
                          (.pruneTip 2 3 true)
                          (.leaf 0))))
                    (.leaf 75)))))
            (.split 3
              (.pruneOrd 8 3)
              (.split 9
                (.split 6
                  (.leaf 97)
                  (.split 5
                    (.pruneOrd 6 5)
                    (.leaf 107)))
                (.split 5
                  (.split 4
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 5
                        (.pruneTip 4 5 true)
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 5)))))
                  (.leaf 331)))))))
      (.split 5
        (.split 5
          (.pruneTip 4 5 true)
          (.split 6
            (.split 7
              (.leaf 64)
              (.leaf 16))
            (.pruneOrd 6 5)))
        (.split 6
          (.split 7
            (.leaf 75)
            (.split 9
              (.leaf 329)
              (.split 8
                (.leaf 73)
                (.split 3
                  (.pruneOrd 8 3)
                  (.leaf 315)))))
          (.split 7
            (.split 9
              (.leaf 137)
              (.split 3
                (.split 2
                  (.pruneTip 2 3 true)
                  (.split 3
                    (.pruneTip 2 3 true)
                    (.split 3
                      (.pruneTip 2 3 true)
                      (.split 8
                        (.leaf 0)
                        (.pruneOrd 8 3)))))
                (.leaf 59)))
            (.split 9
              (.split 8
                (.leaf 265)
                (.split 3
                  (.pruneOrd 8 3)
                  (.leaf 107)))
              (.split 3
                (.split 2
                  (.pruneTip 2 3 true)
                  (.split 3
                    (.pruneTip 2 3 true)
                    (.split 3
                      (.pruneTip 2 3 true)
                      (.split 8
                        (.leaf 0)
                        (.pruneOrd 8 3)))))
                (.leaf 363))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))) tree_rootRRL = true := rfl

private def tree_rootRRR : SWARTree :=
  (.split 3
    (.split 3
      (.pruneTip 2 3 true)
      (.split 8
        (.split 5
          (.split 5
            (.pruneTip 4 5 true)
            (.split 6
              (.leaf 0)
              (.pruneOrd 6 5)))
          (.split 4
            (.split 4
              (.pruneTip 4 5 true)
              (.split 7
                (.leaf 128)
                (.leaf 4)))
            (.split 7
              (.leaf 128)
              (.leaf 4))))
        (.pruneOrd 8 3)))
    (.split 4
      (.split 4
        (.pruneTip 4 5 true)
        (.split 7
          (.split 8
            (.leaf 167)
            (.split 9
              (.leaf 161)
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.leaf 47))))
          (.split 8
            (.split 9
              (.leaf 353)
              (.split 6
                (.leaf 97)
                (.split 5
                  (.pruneOrd 6 5)
                  (.leaf 79))))
            (.split 9
              (.split 6
                (.leaf 97)
                (.split 5
                  (.pruneOrd 6 5)
                  (.leaf 107)))
              (.split 5
                (.split 4
                  (.pruneTip 4 5 true)
                  (.split 5
                    (.pruneTip 4 5 true)
                    (.split 5
                      (.pruneTip 4 5 true)
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 5)))))
                (.leaf 335))))))
      (.split 5
        (.split 5
          (.pruneTip 4 5 true)
          (.split 6
            (.split 7
              (.leaf 64)
              (.leaf 16))
            (.pruneOrd 6 5)))
        (.split 6
          (.split 7
            (.leaf 335)
            (.split 9
              (.leaf 321)
              (.split 8
                (.leaf 65)
                (.leaf 319))))
          (.split 7
            (.split 8
              (.leaf 131)
              (.split 9
                (.leaf 129)
                (.leaf 63)))
            (.split 8
              (.split 9
                (.leaf 257)
                (.leaf 79))
              (.split 9
                (.leaf 107)
                (.leaf 47))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))) tree_rootRRR = true := rfl

private def tree_rootRR : SWARTree := .split 2 tree_rootRRL tree_rootRRR

private lemma ok_rootRR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))) tree_rootRR = true := by
  unfold tree_rootRR; exact checkTree_split_ok ok_rootRRL ok_rootRRR

private def tree_rootR : SWARTree := .split 0 tree_rootRL tree_rootRR

private lemma ok_rootR : checkTree ordsList tipsList (boxHalf (rootBox) 1 true) (splitHalf (getAx 1) true (rootP)) tree_rootR = true := by
  unfold tree_rootR; exact checkTree_split_ok ok_rootRL ok_rootRR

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
  have hd_6_5 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 5 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_8_3 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 5 : ℝ)
    exact hd_6_5
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_8_3

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR11
