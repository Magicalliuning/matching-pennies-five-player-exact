import ElevenMask

/-! Analytic SWAR certificate #0 (`G0`, `code = 729`):
    31 leaves, 106 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR00
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 0
def codeVal : ℕ := 729
def mVec : Fin 7 → ℕ := ![232, 232, 14, 14, 232, 232, 60072]
def siVal : Fin 11 := 5
def sjVal : Fin 11 := 8
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 3), (0, 6), (1, 4), (1, 6), (7, 1), (7, 3), (8, 0), (8, 4), (9, 1), (9, 2), (9, 3)]

def tipsList : List (Idx × Idx × Bool) := []

def directOrdSteps : List OrdStep := [
  { si := 1, sj := 4, u := 0, l := 3, h1 := true, t1 := false, P := (.merge 2 4 (.wire 2 2 4 4 224 224 265) (.wire 2 2 160 544 265 265 656) (.wire 2 2 17 224 265 656 800) (.wire 2 2 5 224 265 644 800) (.wire 2 2 224 265 265 548 644)) },
  { si := 1, sj := 7, u := 0, l := 6, h1 := true, t1 := false, P := (.merge 8 9 (.wire 2 2 257 56 56 324 197) (.wire 2 2 9 576 56 197 676) (.wire 1 1 2 2 72 72 676) (.wire 2 2 5 257 56 164 328) (.wire 2 2 68 56 164 265 321)) },
  { si := 0, sj := 3, u := 1, l := 4, h1 := true, t1 := false, P := (.merge 2 4 (.wire 1 1 4 4 74 74 800) (.wire 1 1 160 544 74 74 656) (.wire 1 1 18 74 224 656 800) (.wire 1 1 6 74 224 644 800) (.wire 1 1 74 74 164 644 800)) },
  { si := 0, sj := 9, u := 1, l := 6, h1 := true, t1 := false, P := (.merge 7 8 (.wire 1 1 130 56 56 196 582) (.wire 1 1 18 320 56 582 804) (.wire 1 1 2 2 80 80 804) (.wire 1 1 6 130 56 208 548) (.wire 1 1 68 56 146 194 548)) },
  { si := 2, sj := 8, u := 7, l := 1, h1 := true, t1 := false, P := (.wire 4 4 56 146 265 832 195) },
  { si := 2, sj := 8, u := 7, l := 3, h1 := false, t1 := true, P := (.merge 0 1 (.wire 1 1 4 4 56 56 832) (.wire 4 4 10 320 320 56 178) (.wire 4 4 264 56 146 194 832) (.wire 4 4 144 56 193 265 832) (.wire 4 4 9 9 176 176 832)) },
  { si := 2, sj := 10, u := 9, l := 0, h1 := true, t1 := false, P := (.wire 4 4 56 146 448 521 579) },
  { si := 2, sj := 10, u := 9, l := 4, h1 := false, t1 := true, P := (.merge 0 1 (.wire 1 1 4 4 56 56 448) (.wire 4 4 520 56 146 448 578) (.wire 4 4 18 18 448 448 552) (.wire 4 4 17 192 192 56 553) (.wire 4 4 144 56 448 521 577)) },
  { si := 2, sj := 8, u := 10, l := 1, h1 := false, t1 := true, P := (.wire 4 4 56 146 194 265 833) },
  { si := 0, sj := 9, u := 10, l := 2, h1 := false, t1 := true, P := (.wire 1 1 56 146 448 582 804) },
  { si := 1, sj := 7, u := 10, l := 3, h1 := false, t1 := true, P := (.merge 0 2 (.wire 1 1 2 2 56 328 880) (.wire 2 2 12 320 320 56 692) (.wire 2 2 264 56 196 832 676) (.wire 2 2 192 56 265 577 672) (.wire 2 2 9 321 328 688 688)) }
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
  (.split 1
    (.split 7
      (.split 9
        (.split 2
          (.split 5
            (.split 8
              (.split 3
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 3))
                (.split 0
                  (.leaf 27)
                  (.split 6
                    (.pruneOrd 0 6)
                    (.leaf 19))))
              (.split 0
                (.pruneOrd 8 0)
                (.split 3
                  (.pruneOrd 0 3)
                  (.split 4
                    (.pruneOrd 8 4)
                    (.split 6
                      (.pruneOrd 0 6)
                      (.leaf 0))))))
            (.split 4
              (.split 8
                (.leaf 127)
                (.pruneOrd 8 4))
              (.split 6
                (.split 0
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 0))
                  (.pruneOrd 0 6))
                (.split 8
                  (.split 3
                    (.split 0
                      (.leaf 0)
                      (.pruneOrd 0 3))
                    (.leaf 0))
                  (.split 0
                    (.pruneOrd 8 0)
                    (.split 3
                      (.pruneOrd 0 3)
                      (.leaf 0)))))))
          (.split 0
            (.split 8
              (.split 4
                (.split 3
                  (.leaf 47)
                  (.split 5
                    (.leaf 17)
                    (.leaf 20)))
                (.split 3
                  (.split 5
                    (.split 0
                      (.split 8
                        (.leaf 0)
                        (.pruneOrd 8 0))
                      (.split 3
                        (.pruneOrd 0 3)
                        (.leaf 3)))
                    (.leaf 7))
                  (.split 5
                    (.leaf 15)
                    (.leaf 8))))
              (.pruneOrd 8 0))
            (.split 3
              (.pruneOrd 0 3)
              (.split 6
                (.pruneOrd 0 6)
                (.split 4
                  (.split 8
                    (.leaf 55)
                    (.pruneOrd 8 4))
                  (.split 5
                    (.leaf 447)
                    (.leaf 407)))))))
        (.pruneOrd 9 1))
      (.pruneOrd 7 1))
    (.split 4
      (.pruneOrd 1 4)
      (.split 6
        (.pruneOrd 1 6)
        (.split 2
          (.split 9
            (.split 5
              (.split 0
                (.split 8
                  (.leaf 13)
                  (.pruneOrd 8 0))
                (.split 3
                  (.pruneOrd 0 3)
                  (.leaf 286)))
              (.split 0
                (.split 8
                  (.leaf 11)
                  (.pruneOrd 8 0))
                (.split 3
                  (.pruneOrd 0 3)
                  (.leaf 279))))
            (.pruneOrd 9 2))
          (.split 3
            (.split 0
              (.split 7
                (.split 8
                  (.split 9
                    (.split 5
                      (.leaf 1)
                      (.leaf 1))
                    (.pruneOrd 9 3))
                  (.pruneOrd 8 0))
                (.pruneOrd 7 3))
              (.pruneOrd 0 3))
            (.split 0
              (.split 8
                (.split 5
                  (.leaf 703)
                  (.leaf 143))
                (.pruneOrd 8 0))
              (.split 5
                (.split 7
                  (.leaf 959)
                  (.leaf 633))
                (.leaf 927))))))))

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
  have hd_0_3 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_0_6 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_1_4 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_1_6 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_7_1 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_7_3 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_9_0 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_9_4 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_10_1 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_10_2 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_10_3 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_0_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_0_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_1_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_1_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_7_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_7_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_9_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_9_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_10_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_10_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_10_3

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR00
