import ElevenMask

/-! Analytic SWAR certificate #6 (`G10`, `code = 17`):
    172 leaves, 269 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR06
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 10
def codeVal : ℕ := 17
def mVec : Fin 7 → ℕ := ![0, 14, 232, 14, 232, 232, 232]
def siVal : Fin 11 := 7
def sjVal : Fin 11 := 10
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 2), (1, 2), (3, 2), (4, 2), (4, 6), (5, 2), (6, 2), (8, 2), (8, 6), (8, 9), (9, 2)]

def tipsList : List (Idx × Idx × Bool) := [(0, 1, false)]

def directOrdSteps : List OrdStep := [
  { si := 1, sj := 4, u := 0, l := 2, h1 := true, t1 := false, P := (.wire 1 1 14 112 296 578 916) },
  { si := 0, sj := 8, u := 1, l := 2, h1 := true, t1 := false, P := (.wire 2 2 37 224 328 769 668) },
  { si := 4, sj := 7, u := 3, l := 2, h1 := false, t1 := true, P := (.merge 5 6 (.wire 32 32 3 18 28 268 897) (.wire 16 16 3 3 68 132 456) (.wire 4 4 3 18 80 328 897) (.wire 16 16 3 3 12 36 296) (.wire 4 4 3 18 48 393 424)) },
  { si := 3, sj := 6, u := 4, l := 2, h1 := false, t1 := true, P := (.merge 1 4 (.wire 8 8 3 100 164 578 897) (.wire 1 1 8 8 84 164 752) (.wire 0 0 0 0 0 0 0) (.wire 8 8 3 100 164 578 897) (.wire 4 4 8 8 3 897 738)) },
  { si := 3, sj := 9, u := 4, l := 6, h1 := false, t1 := true, P := (.merge 7 9 (.wire 8 8 3 3 196 224 292) (.wire 8 8 3 3 36 68 96) (.wire 8 8 3 96 96 530 773) (.wire 8 8 3 100 146 224 261) (.wire 8 8 3 3 192 192 292)) },
  { si := 3, sj := 6, u := 5, l := 2, h1 := false, t1 := true, P := (.wire 8 8 3 100 164 594 897) },
  { si := 4, sj := 10, u := 6, l := 2, h1 := false, t1 := true, P := (.merge 3 9 (.wire 8 8 3 18 164 277 480) (.wire 16 16 3 3 516 516 480) (.wire 4 4 3 18 576 529 224) (.wire 3 12 12 17 18 480 480) (.wire 4 4 3 3 24 24 480)) },
  { si := 3, sj := 9, u := 8, l := 2, h1 := false, t1 := true, P := (.wire 8 8 3 224 224 534 773) },
  { si := 5, sj := 7, u := 8, l := 6, h1 := false, t1 := true, P := (.merge 4 9 (.wire 32 32 3 18 76 76 401) (.wire 32 32 3 12 12 834 961) (.wire 4 4 32 32 3 3 328) (.wire 32 32 3 22 28 328 385) (.wire 32 32 3 3 320 320 28)) },
  { si := 4, sj := 10, u := 8, l := 9, h1 := true, t1 := false, P := (.merge 0 9 (.wire 3 17 18 224 224 268 268) (.wire 2 2 536 224 224 268 784) (.wire 0 0 0 0 0 0 0) (.wire 3 17 18 224 224 268 268) (.wire 3 3 24 24 320 100 292)) },
  { si := 5, sj := 7, u := 9, l := 2, h1 := false, t1 := true, P := (.merge 2 9 (.wire 4 4 32 32 3 3 344) (.wire 0 0 0 0 0 0 0) (.wire 32 32 3 24 72 530 641) (.wire 32 32 3 22 76 385 344) (.wire 4 4 32 32 3 3 344)) }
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
  (.split 3
    (.split 4
      (.split 5
        (.split 6
          (.split 8
            (.split 9
              (.leaf 1)
              (.pruneOrd 9 2))
            (.pruneOrd 8 2))
          (.pruneOrd 6 2))
        (.pruneOrd 5 2))
      (.pruneOrd 4 2))
    (.pruneOrd 3 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))) tree_rootLLL = true := rfl

private def tree_rootLLRLLL : SWARTree :=
  (.split 4
    (.split 8
      (.split 5
        (.leaf 1)
        (.split 0
          (.leaf 742)
          (.leaf 751)))
      (.pruneOrd 8 6))
    (.pruneOrd 4 6))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))))) tree_rootLLRLLL = true := rfl

private def tree_rootLLRLLRLL : SWARTree :=
  (.split 0
    (.leaf 695)
    (.split 1
      (.split 3
        (.leaf 53)
        (.split 5
          (.leaf 129)
          (.leaf 417)))
      (.split 3
        (.leaf 695)
        (.split 5
          (.leaf 1)
          (.leaf 179)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRLLRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 true) 8 false) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 8) false (splitHalf (getAx 6) true (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))))))) tree_rootLLRLLRLL = true := rfl

private def tree_rootLLRLLRLR : SWARTree :=
  (.split 0
    (.split 1
      (.leaf 144)
      (.split 7
        (.leaf 49)
        (.split 4
          (.leaf 0)
          (.split 9
            (.leaf 0)
            (.split 1
              (.leaf 128)
              (.leaf 128))))))
    (.split 1
      (.split 7
        (.leaf 1)
        (.split 4
          (.leaf 0)
          (.split 9
            (.leaf 0)
            (.split 0
              (.leaf 128)
              (.leaf 128)))))
      (.split 7
        (.split 4
          (.leaf 0)
          (.split 9
            (.leaf 0)
            (.split 0
              (.leaf 2)
              (.leaf 2))))
        (.split 4
          (.leaf 0)
          (.split 9
            (.leaf 0)
            (.split 0
              (.split 1
                (.split 7
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0))
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0)))
                (.split 7
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0))
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0))))
              (.split 1
                (.split 7
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0))
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0)))
                (.split 7
                  (.split 2
                    (.split 4
                      (.split 5
                        (.split 6
                          (.split 9
                            (.leaf 0)
                            (.pruneOrd 9 2))
                          (.pruneOrd 6 2))
                        (.pruneOrd 5 2))
                      (.pruneOrd 4 2))
                    (.leaf 0))
                  (.leaf 0)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRLLRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 true) 8 false) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 8) false (splitHalf (getAx 6) true (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))))))) tree_rootLLRLLRLR = true := rfl

private def tree_rootLLRLLRL : SWARTree := .split 5 tree_rootLLRLLRLL tree_rootLLRLLRLR

private lemma ok_rootLLRLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 true) 8 false) (splitHalf (getAx 8) false (splitHalf (getAx 6) true (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))))) tree_rootLLRLLRL = true := by
  unfold tree_rootLLRLLRL; exact checkTree_split_ok ok_rootLLRLLRLL ok_rootLLRLLRLR

private def tree_rootLLRLLRR : SWARTree :=
  (.split 9
    (.pruneOrd 8 9)
    (.split 5
      (.leaf 35)
      (.leaf 352)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 true) 8 true) (splitHalf (getAx 8) true (splitHalf (getAx 6) true (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))))) tree_rootLLRLLRR = true := rfl

private def tree_rootLLRLLR : SWARTree := .split 8 tree_rootLLRLLRL tree_rootLLRLLRR

private lemma ok_rootLLRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))))) tree_rootLLRLLR = true := by
  unfold tree_rootLLRLLR; exact checkTree_split_ok ok_rootLLRLLRL ok_rootLLRLLRR

private def tree_rootLLRLL : SWARTree := .split 6 tree_rootLLRLLL tree_rootLLRLLR

private lemma ok_rootLLRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRLL = true := by
  unfold tree_rootLLRLL; exact checkTree_split_ok ok_rootLLRLLL ok_rootLLRLLR

private def tree_rootLLRLR : SWARTree :=
  (.split 6
    (.split 4
      (.split 8
        (.split 5
          (.leaf 1)
          (.split 0
            (.leaf 38)
            (.leaf 39)))
        (.pruneOrd 8 6))
      (.pruneOrd 4 6))
    (.split 8
      (.split 5
        (.split 0
          (.leaf 562)
          (.leaf 306))
        (.split 0
          (.leaf 18)
          (.split 1
            (.leaf 1)
            (.leaf 19))))
      (.split 9
        (.pruneOrd 8 9)
        (.leaf 1))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRLR = true := rfl

private def tree_rootLLRL : SWARTree := .split 7 tree_rootLLRLL tree_rootLLRLR

private lemma ok_rootLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))) tree_rootLLRL = true := by
  unfold tree_rootLLRL; exact checkTree_split_ok ok_rootLLRLL ok_rootLLRLR

private def tree_rootLLRRL : SWARTree :=
  (.split 6
    (.split 4
      (.split 8
        (.split 9
          (.split 0
            (.split 1
              (.split 6
                (.split 4
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 6))
                  (.pruneOrd 4 6))
                (.leaf 640))
              (.split 6
                (.split 4
                  (.split 8
                    (.leaf 2)
                    (.pruneOrd 8 6))
                  (.pruneOrd 4 6))
                (.split 7
                  (.leaf 2)
                  (.leaf 642))))
            (.split 1
              (.split 6
                (.split 4
                  (.split 8
                    (.leaf 641)
                    (.pruneOrd 8 6))
                  (.pruneOrd 4 6))
                (.split 7
                  (.leaf 0)
                  (.split 9
                    (.split 8
                      (.leaf 0)
                      (.pruneOrd 8 9))
                    (.leaf 33))))
              (.split 6
                (.split 4
                  (.split 8
                    (.leaf 643)
                    (.pruneOrd 8 6))
                  (.pruneOrd 4 6))
                (.split 7
                  (.leaf 578)
                  (.split 9
                    (.split 8
                      (.leaf 0)
                      (.pruneOrd 8 9))
                    (.leaf 1))))))
          (.split 5
            (.leaf 1)
            (.split 0
              (.split 1
                (.leaf 4)
                (.split 2
                  (.split 3
                    (.split 5
                      (.split 9
                        (.leaf 0)
                        (.pruneOrd 9 2))
                      (.pruneOrd 5 2))
                    (.pruneOrd 3 2))
                  (.leaf 0)))
              (.split 1
                (.split 2
                  (.split 3
                    (.split 5
                      (.split 9
                        (.leaf 0)
                        (.pruneOrd 9 2))
                      (.pruneOrd 5 2))
                    (.pruneOrd 3 2))
                  (.leaf 0))
                (.leaf 79)))))
        (.pruneOrd 8 6))
      (.pruneOrd 4 6))
    (.split 8
      (.split 5
        (.split 0
          (.leaf 34)
          (.split 1
            (.split 5
              (.leaf 129)
              (.leaf 417))
            (.split 5
              (.leaf 1)
              (.leaf 161))))
        (.split 9
          (.split 0
            (.split 1
              (.leaf 0)
              (.leaf 130))
            (.split 1
              (.leaf 129)
              (.split 7
                (.leaf 0)
                (.leaf 1))))
          (.leaf 1)))
      (.split 9
        (.pruneOrd 8 9)
        (.split 0
          (.leaf 130)
          (.leaf 130)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRRL = true := rfl

private def tree_rootLLRRR : SWARTree :=
  (.split 8
    (.split 9
      (.split 6
        (.split 4
          (.split 0
            (.split 1
              (.leaf 64)
              (.leaf 66))
            (.split 1
              (.leaf 577)
              (.leaf 579)))
          (.pruneOrd 4 6))
        (.split 5
          (.split 0
            (.leaf 2)
            (.leaf 291))
          (.leaf 3)))
      (.split 5
        (.leaf 1)
        (.split 0
          (.split 1
            (.leaf 4)
            (.split 2
              (.split 3
                (.split 5
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 2))
                  (.pruneOrd 5 2))
                (.pruneOrd 3 2))
              (.leaf 0)))
          (.split 6
            (.split 4
              (.split 1
                (.split 2
                  (.split 3
                    (.split 5
                      (.split 9
                        (.leaf 0)
                        (.pruneOrd 9 2))
                      (.pruneOrd 5 2))
                    (.pruneOrd 3 2))
                  (.leaf 0))
                (.leaf 15))
              (.pruneOrd 4 6))
            (.leaf 0)))))
    (.split 6
      (.pruneOrd 8 6)
      (.split 9
        (.pruneOrd 8 9)
        (.leaf 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))))) tree_rootLLRRR = true := rfl

private def tree_rootLLRR : SWARTree := .split 7 tree_rootLLRRL tree_rootLLRRR

private lemma ok_rootLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))))) tree_rootLLRR = true := by
  unfold tree_rootLLRR; exact checkTree_split_ok ok_rootLLRRL ok_rootLLRRR

private def tree_rootLLR : SWARTree := .split 3 tree_rootLLRL tree_rootLLRR

private lemma ok_rootLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 false) 0 false) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP)))) tree_rootLLR = true := by
  unfold tree_rootLLR; exact checkTree_split_ok ok_rootLLRL ok_rootLLRR

private def tree_rootLL : SWARTree := .split 2 tree_rootLLL tree_rootLLR

private lemma ok_rootLL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 false) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 1) false (rootP))) tree_rootLL = true := by
  unfold tree_rootLL; exact checkTree_split_ok ok_rootLLL ok_rootLLR

private def tree_rootLR : SWARTree :=
  (.split 0
    (.split 2
      (.pruneOrd 0 2)
      (.split 3
        (.split 6
          (.split 4
            (.split 8
              (.split 5
                (.leaf 236)
                (.split 7
                  (.leaf 6)
                  (.leaf 4)))
              (.pruneOrd 8 6))
            (.pruneOrd 4 6))
          (.split 7
            (.split 8
              (.split 5
                (.split 1
                  (.leaf 432)
                  (.leaf 178))
                (.split 1
                  (.leaf 144)
                  (.split 7
                    (.leaf 0)
                    (.leaf 2))))
              (.split 9
                (.pruneOrd 8 9)
                (.leaf 0)))
            (.split 8
              (.split 5
                (.leaf 50)
                (.leaf 2))
              (.split 9
                (.pruneOrd 8 9)
                (.leaf 0)))))
        (.split 7
          (.split 8
            (.split 9
              (.split 6
                (.split 4
                  (.split 1
                    (.split 6
                      (.split 4
                        (.split 8
                          (.leaf 2)
                          (.pruneOrd 8 6))
                        (.pruneOrd 4 6))
                      (.split 7
                        (.leaf 0)
                        (.leaf 192)))
                    (.split 6
                      (.split 4
                        (.split 8
                          (.leaf 0)
                          (.pruneOrd 8 6))
                        (.pruneOrd 4 6))
                      (.split 7
                        (.leaf 0)
                        (.leaf 64))))
                  (.pruneOrd 4 6))
                (.split 5
                  (.split 1
                    (.leaf 416)
                    (.leaf 160))
                  (.leaf 130)))
              (.split 6
                (.split 4
                  (.split 5
                    (.leaf 0)
                    (.leaf 14))
                  (.pruneOrd 4 6))
                (.leaf 34)))
            (.split 6
              (.pruneOrd 8 6)
              (.split 9
                (.pruneOrd 8 9)
                (.leaf 0))))
          (.split 9
            (.split 8
              (.split 6
                (.split 4
                  (.leaf 576)
                  (.pruneOrd 4 6))
                (.split 5
                  (.leaf 32)
                  (.leaf 0)))
              (.pruneOrd 8 9))
            (.split 5
              (.leaf 0)
              (.leaf 78))))))
    (.pruneTip 0 1 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 false) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 1) false (rootP))) tree_rootLR = true := rfl

private def tree_rootL : SWARTree := .split 0 tree_rootLL tree_rootLR

private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 1 false) (splitHalf (getAx 1) false (rootP)) tree_rootL = true := by
  unfold tree_rootL; exact checkTree_split_ok ok_rootLL ok_rootLR

private def tree_rootRLL : SWARTree :=
  (.pruneOrd 1 2)

set_option maxRecDepth 100000 in
private lemma ok_rootRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 1 false) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 1) false (splitHalf (getAx 1) true (rootP)))) tree_rootRLL = true := by
  unfold tree_rootRLL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRLRL : SWARTree :=
  (.split 3
    (.split 4
      (.split 7
        (.split 6
          (.split 8
            (.split 5
              (.leaf 0)
              (.leaf 69))
            (.pruneOrd 8 6))
          (.split 8
            (.split 5
              (.leaf 33)
              (.leaf 0))
            (.split 9
              (.pruneOrd 8 9)
              (.leaf 0))))
        (.split 8
          (.split 5
            (.leaf 0)
            (.leaf 5))
          (.split 6
            (.pruneOrd 8 6)
            (.split 9
              (.pruneOrd 8 9)
              (.leaf 0)))))
      (.split 6
        (.pruneOrd 4 6)
        (.split 7
          (.split 5
            (.split 9
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 9))
              (.leaf 32))
            (.split 9
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 9))
              (.split 0
                (.split 8
                  (.leaf 128)
                  (.leaf 352))
                (.split 7
                  (.leaf 256)
                  (.leaf 1)))))
          (.split 9
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 9))
            (.leaf 1)))))
    (.split 7
      (.split 6
        (.split 4
          (.split 8
            (.split 9
              (.split 0
                (.split 6
                  (.split 4
                    (.split 8
                      (.leaf 0)
                      (.pruneOrd 8 6))
                    (.pruneOrd 4 6))
                  (.leaf 129))
                (.split 6
                  (.split 4
                    (.split 8
                      (.leaf 0)
                      (.pruneOrd 8 6))
                    (.pruneOrd 4 6))
                  (.leaf 641)))
              (.split 5
                (.leaf 0)
                (.leaf 13)))
            (.pruneOrd 8 6))
          (.pruneOrd 4 6))
        (.split 9
          (.split 8
            (.split 5
              (.leaf 33)
              (.leaf 129))
            (.pruneOrd 8 9))
          (.leaf 161)))
      (.split 9
        (.split 8
          (.split 6
            (.split 4
              (.leaf 65)
              (.pruneOrd 4 6))
            (.leaf 33))
          (.pruneOrd 8 9))
        (.split 5
          (.leaf 64)
          (.split 6
            (.split 4
              (.split 8
                (.leaf 12)
                (.pruneOrd 8 6))
              (.pruneOrd 4 6))
            (.leaf 0))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 1 false) 2 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 2) true (splitHalf (getAx 1) false (splitHalf (getAx 1) true (rootP))))) tree_rootRLRL = true := rfl

private def tree_rootRLRR : SWARTree :=
  (.split 0
    (.split 0
      (.split 1
        (.split 3
          (.split 6
            (.split 4
              (.split 8
                (.leaf 188)
                (.pruneOrd 8 6))
              (.pruneOrd 4 6))
            (.split 7
              (.leaf 956)
              (.leaf 816)))
          (.split 7
            (.split 6
              (.split 4
                (.split 8
                  (.split 9
                    (.leaf 64)
                    (.leaf 32))
                  (.pruneOrd 8 6))
                (.pruneOrd 4 6))
              (.leaf 428))
            (.split 6
              (.split 4
                (.split 8
                  (.leaf 544)
                  (.pruneOrd 8 6))
                (.pruneOrd 4 6))
              (.leaf 288))))
        (.pruneTip 0 1 false))
      (.pruneTip 0 1 false))
    (.pruneTip 0 1 false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 1 false) 2 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 2) true (splitHalf (getAx 1) false (splitHalf (getAx 1) true (rootP))))) tree_rootRLRR = true := rfl

private def tree_rootRLR : SWARTree := .split 0 tree_rootRLRL tree_rootRLRR

private lemma ok_rootRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 1 false) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 1) false (splitHalf (getAx 1) true (rootP)))) tree_rootRLR = true := by
  unfold tree_rootRLR; exact checkTree_split_ok ok_rootRLRL ok_rootRLRR

private def tree_rootRL : SWARTree := .split 2 tree_rootRLL tree_rootRLR

private lemma ok_rootRL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 true) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 1) true (rootP))) tree_rootRL = true := by
  unfold tree_rootRL; exact checkTree_split_ok ok_rootRLL ok_rootRLR

private def tree_rootRR : SWARTree :=
  (.pruneTip 0 1 false)

set_option maxRecDepth 100000 in
private lemma ok_rootRR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 true) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 1) true (rootP))) tree_rootRR = true := by
  unfold tree_rootRR; exact checkTree_pruneTip_irrel _ rfl

private def tree_rootR : SWARTree := .split 1 tree_rootRL tree_rootRR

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
  have hd_0_2 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_1_2 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_3_2 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_4_2 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_4_6 : (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_5_2 : (qEff flip S.F 5 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_6_2 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_8_2 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_8_6 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_8_9 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_9_2 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 2 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_0_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_1_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_3_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_4_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 4 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_4_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 5 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_5_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_6_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_8_2
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_8_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ)
    exact hd_8_9
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 2 : ℝ)
    exact hd_9_2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR06
