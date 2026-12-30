import ElevenMask

/-! Analytic SWAR certificate #1 (`G0`, `code = 729`):
    31 leaves, 116 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR01
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 0
def codeVal : ℕ := 729
def mVec : Fin 7 → ℕ := ![232, 232, 14, 14, 232, 232, 60616]
def siVal : Fin 11 := 2
def sjVal : Fin 11 := 8
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(3, 0), (3, 6), (4, 1), (4, 6), (7, 0), (7, 1), (7, 4), (8, 0), (8, 1), (8, 3), (9, 0), (9, 1), (9, 4), (9, 5)]

def tipsList : List (Idx × Idx × Bool) := []

def directOrdSteps : List OrdStep := [
  { si := 1, sj := 4, u := 3, l := 0, h1 := true, t1 := false, P := (.merge 2 4 (.wire 2 2 4 4 224 224 265) (.wire 2 2 24 224 265 656 800) (.wire 2 2 224 265 265 560 656) (.wire 2 2 160 544 265 265 644) (.wire 2 2 12 224 265 644 800)) },
  { si := 4, sj := 7, u := 3, l := 6, h1 := true, t1 := false, P := (.merge 8 9 (.wire 16 16 264 7 7 352 232) (.wire 16 16 9 576 7 232 676) (.wire 8 8 16 16 65 65 676) (.wire 16 16 40 264 7 164 321) (.wire 16 16 96 7 164 265 328)) },
  { si := 0, sj := 3, u := 4, l := 1, h1 := true, t1 := false, P := (.merge 2 4 (.wire 1 1 4 4 74 74 800) (.wire 1 1 24 74 224 656 800) (.wire 1 1 74 74 176 656 800) (.wire 1 1 160 544 74 74 644) (.wire 1 1 12 74 224 644 800)) },
  { si := 3, sj := 9, u := 4, l := 6, h1 := true, t1 := false, P := (.merge 7 8 (.wire 8 8 144 7 7 224 624) (.wire 8 8 18 320 7 624 804) (.wire 8 8 16 16 66 66 804) (.wire 8 8 48 144 7 194 548) (.wire 8 8 96 7 146 208 548)) },
  { si := 5, sj := 8, u := 7, l := 0, h1 := false, t1 := true, P := (.merge 0 3 (.wire 1 1 32 32 832 832 150) (.wire 32 32 6 6 264 320 216) (.wire 32 32 64 64 6 6 24) (.wire 32 32 17 320 320 7 150) (.wire 32 32 257 7 146 208 832)) },
  { si := 5, sj := 8, u := 7, l := 4, h1 := true, t1 := false, P := (.wire 32 32 7 146 265 832 216) },
  { si := 5, sj := 10, u := 9, l := 1, h1 := false, t1 := true, P := (.merge 1 4 (.wire 2 2 32 32 448 448 525) (.wire 32 32 5 5 144 192 600) (.wire 32 32 64 64 5 5 24) (.wire 32 32 10 192 192 7 525) (.wire 32 32 130 7 448 521 584)) },
  { si := 5, sj := 10, u := 9, l := 3, h1 := true, t1 := false, P := (.wire 32 32 7 146 448 521 600) },
  { si := 4, sj := 7, u := 10, l := 0, h1 := false, t1 := true, P := (.merge 3 5 (.wire 8 8 16 16 7 321 838) (.wire 16 16 33 320 320 7 678) (.wire 16 16 257 7 224 832 676) (.wire 16 16 192 7 265 584 644) (.wire 16 16 9 321 328 646 646)) },
  { si := 3, sj := 9, u := 10, l := 1, h1 := false, t1 := true, P := (.merge 4 5 (.wire 8 8 16 16 7 7 448) (.wire 8 8 34 192 192 7 805) (.wire 8 8 130 7 448 608 804) (.wire 8 8 320 7 146 592 772) (.wire 8 8 6 18 208 448 773)) },
  { si := 5, sj := 8, u := 10, l := 4, h1 := false, t1 := true, P := (.wire 32 32 7 146 208 265 840) },
  { si := 1, sj := 4, u := 10, l := 5, h1 := false, t1 := true, P := (.wire 2 2 224 265 265 564 660) }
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
  (.split 2
    (.split 0
      (.split 3
        (.split 7
          (.split 8
            (.split 9
              (.split 1
                (.split 4
                  (.leaf 0)
                  (.pruneOrd 4 1))
                (.split 4
                  (.split 0
                    (.split 3
                      (.split 7
                        (.split 8
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 0))
                          (.pruneOrd 8 0))
                        (.pruneOrd 7 0))
                      (.pruneOrd 3 0))
                    (.leaf 31))
                  (.split 6
                    (.pruneOrd 4 6)
                    (.leaf 1))))
              (.pruneOrd 9 0))
            (.pruneOrd 8 0))
          (.pruneOrd 7 0))
        (.pruneOrd 3 0))
      (.split 1
        (.split 4
          (.split 7
            (.split 8
              (.split 9
                (.split 3
                  (.leaf 15)
                  (.split 6
                    (.pruneOrd 3 6)
                    (.leaf 33)))
                (.pruneOrd 9 1))
              (.pruneOrd 8 1))
            (.pruneOrd 7 1))
          (.pruneOrd 4 1))
        (.split 3
          (.split 8
            (.split 7
              (.split 4
                (.split 9
                  (.leaf 111)
                  (.pruneOrd 9 4))
                (.split 6
                  (.pruneOrd 4 6)
                  (.split 5
                    (.split 9
                      (.leaf 0)
                      (.pruneOrd 9 5))
                    (.leaf 671))))
              (.split 4
                (.pruneOrd 7 4)
                (.split 6
                  (.pruneOrd 4 6)
                  (.split 5
                    (.split 9
                      (.leaf 0)
                      (.pruneOrd 9 5))
                    (.leaf 715)))))
            (.pruneOrd 8 3))
          (.split 6
            (.pruneOrd 3 6)
            (.split 5
              (.split 9
                (.split 7
                  (.split 4
                    (.split 8
                      (.leaf 4)
                      (.leaf 0))
                    (.leaf 310))
                  (.split 4
                    (.pruneOrd 7 4)
                    (.leaf 0)))
                (.pruneOrd 9 5))
              (.split 7
                (.split 9
                  (.split 4
                    (.leaf 447)
                    (.leaf 439))
                  (.split 4
                    (.pruneOrd 9 4)
                    (.leaf 0)))
                (.split 4
                  (.pruneOrd 7 4)
                  (.leaf 591))))))))
    (.split 1
      (.split 4
        (.split 7
          (.split 8
            (.split 9
              (.split 0
                (.split 3
                  (.leaf 63)
                  (.pruneOrd 3 0))
                (.leaf 111))
              (.pruneOrd 9 1))
            (.pruneOrd 8 1))
          (.pruneOrd 7 1))
        (.pruneOrd 4 1))
      (.split 3
        (.split 8
          (.split 0
            (.split 7
              (.split 9
                (.split 4
                  (.leaf 127)
                  (.split 6
                    (.pruneOrd 4 6)
                    (.leaf 63)))
                (.pruneOrd 9 0))
              (.pruneOrd 7 0))
            (.split 4
              (.split 7
                (.split 9
                  (.leaf 45)
                  (.pruneOrd 9 4))
                (.pruneOrd 7 4))
              (.split 6
                (.pruneOrd 4 6)
                (.split 5
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 5))
                  (.leaf 155)))))
          (.pruneOrd 8 3))
        (.split 0
          (.pruneOrd 3 0)
          (.split 6
            (.pruneOrd 3 6)
            (.split 5
              (.split 9
                (.split 7
                  (.split 4
                    (.leaf 312)
                    (.leaf 306))
                  (.split 4
                    (.pruneOrd 7 4)
                    (.leaf 0)))
                (.pruneOrd 9 5))
              (.split 4
                (.split 7
                  (.split 9
                    (.leaf 443)
                    (.pruneOrd 9 4))
                  (.pruneOrd 7 4))
                (.leaf 959))))))))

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
  have hd_3_0 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_3_6 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_4_1 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_4_6 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_7_0 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_7_4 : (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_9_1 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_9_3 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_10_0 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_10_1 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_10_4 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  have hd_10_5 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 5 : ℝ) :=
    hdir (directOrdSteps[11]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_3_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_3_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_4_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_4_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_7_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_7_4.trans (hd_4_1)
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 7 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_7_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_9_3.trans (hd_3_0)
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_9_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_9_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_10_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_10_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_10_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 5 : ℝ)
    exact hd_10_5

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR01
