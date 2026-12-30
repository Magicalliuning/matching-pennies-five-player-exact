import ElevenMask

/-! Analytic SWAR certificate #3 (`G2`, `code = 3267`):
    277 leaves, 271 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR03
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 2
def codeVal : ℕ := 3267
def mVec : Fin 7 → ℕ := ![232, 1, 1, 232, 14, 14, 14]
def siVal : Fin 11 := 2
def sjVal : Fin 11 := 5
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 6), (7, 3), (8, 3), (8, 4), (8, 5), (8, 6), (9, 1), (9, 4), (9, 5), (9, 7)]

def tipsList : List (Idx × Idx × Bool) := []

def directOrdSteps : List OrdStep := [
  { si := 2, sj := 5, u := 0, l := 3, h1 := true, t1 := false, P := (.merge 0 8 (.wire 1 1 68 530 672 30 232) (.wire 0 0 0 0 0 0 0) (.wire 4 4 384 530 530 360 232) (.wire 5 68 129 160 104 530 530) (.wire 1 1 68 530 672 30 232)) },
  { si := 2, sj := 5, u := 0, l := 4, h1 := true, t1 := false, P := (.merge 1 4 (.wire 2 2 5 68 104 385 672) (.wire 68 528 544 28 104 385 385) (.wire 1 1 4 4 104 104 400) (.wire 3 5 6 384 384 104 104) (.wire 12 68 514 514 104 385 385)) },
  { si := 7, sj := 9, u := 0, l := 6, h1 := true, t1 := false, P := (.merge 1 2 (.wire 2 2 129 56 56 833 960) (.wire 5 5 160 528 576 56 200) (.wire 1 1 16 16 160 160 836) (.wire 3 18 129 160 56 832 832) (.wire 1 1 160 56 530 578 456)) },
  { si := 2, sj := 5, u := 0, l := 7, h1 := true, t1 := false, P := (.merge 0 8 (.wire 1 1 28 70 530 672 232) (.wire 0 0 0 0 0 0 0) (.wire 4 4 384 530 530 360 232) (.wire 5 68 129 160 104 530 530) (.wire 1 1 28 70 530 672 232)) },
  { si := 6, sj := 10, u := 1, l := 3, h1 := true, t1 := false, P := (.merge 0 8 (.wire 1 1 64 64 18 18 676) (.wire 64 64 6 6 768 768 56) (.wire 2 2 64 64 768 768 60) (.wire 64 64 3 18 513 672 188) (.wire 64 64 18 18 513 165 676)) },
  { si := 6, sj := 10, u := 1, l := 7, h1 := true, t1 := false, P := (.merge 1 2 (.wire 2 2 64 64 56 56 769) (.wire 0 0 0 0 0 0 0) (.wire 16 16 64 64 5 769 676) (.wire 64 64 3 18 513 56 672) (.wire 2 2 64 64 56 56 769)) },
  { si := 4, sj := 10, u := 8, l := 3, h1 := true, t1 := false, P := (.merge 0 1 (.wire 1 1 16 16 320 320 676) (.wire 16 16 6 6 320 320 672) (.wire 16 16 256 256 6 6 712) (.wire 16 16 5 257 320 164 744) (.wire 16 16 5 320 320 673 676)) },
  { si := 0, sj := 2, u := 9, l := 3, h1 := true, t1 := false, P := (.merge 1 2 (.wire 1 1 336 336 522 672 170) (.wire 1 1 520 544 336 228 412) (.wire 1 1 8 8 336 336 672) (.wire 1 1 160 160 336 336 522) (.wire 1 1 24 96 336 522 672)) },
  { si := 1, sj := 2, u := 9, l := 4, h1 := true, t1 := false, P := (.merge 0 3 (.wire 2 2 257 21 100 336 672) (.wire 2 2 160 384 28 100 336) (.wire 2 2 256 256 100 100 648) (.wire 2 2 129 160 257 100 336) (.wire 2 2 20 100 336 385 672)) },
  { si := 1, sj := 2, u := 9, l := 6, h1 := true, t1 := false, P := (.merge 0 5 (.wire 2 2 28 69 336 641 904) (.wire 2 2 160 384 28 100 336) (.wire 2 2 256 256 28 28 672) (.wire 2 2 129 257 384 28 28) (.wire 2 2 68 640 640 28 336)) },
  { si := 0, sj := 2, u := 9, l := 7, h1 := false, t1 := true, P := (.wire 1 1 28 100 522 672 464) },
  { si := 0, sj := 8, u := 10, l := 1, h1 := true, t1 := false, P := (.wire 1 1 56 200 530 420 582) },
  { si := 1, sj := 2, u := 10, l := 4, h1 := false, t1 := true, P := (.wire 2 2 40 28 100 385 385) },
  { si := 1, sj := 2, u := 10, l := 6, h1 := false, t1 := true, P := (.wire 2 2 40 28 100 385 385) },
  { si := 0, sj := 1, u := 10, l := 8, h1 := true, t1 := false, P := (.wire 1 1 28 100 672 338 904) }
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

private def tree_rootLL : SWARTree :=
  (.split 0
    (.split 8
      (.split 9
        (.split 4
          (.leaf 195)
          (.split 1
            (.leaf 211)
            (.split 3
              (.pruneOrd 1 3)
              (.split 6
                (.pruneOrd 1 6)
                (.split 0
                  (.leaf 146)
                  (.split 5
                    (.pruneOrd 0 5)
                    (.leaf 146)))))))
        (.pruneOrd 9 5))
      (.pruneOrd 8 5))
    (.pruneOrd 0 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 false) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))) tree_rootLL = true := rfl

private def tree_rootLRL : SWARTree :=
  (.split 0
    (.split 8
      (.split 9
        (.split 1
          (.leaf 203)
          (.split 3
            (.pruneOrd 1 3)
            (.split 6
              (.pruneOrd 1 6)
              (.leaf 235))))
        (.pruneOrd 9 4))
      (.pruneOrd 8 4))
    (.pruneOrd 0 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))) tree_rootLRL = true := rfl

private def tree_rootLRRLLL : SWARTree :=
  (.split 0
    (.split 8
      (.leaf 155)
      (.pruneOrd 8 6))
    (.pruneOrd 0 6))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 false) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))))) tree_rootLRRLLL = true := rfl

private def tree_rootLRRLLRL : SWARTree :=
  (.split 3
    (.split 7
      (.split 8
        (.leaf 0)
        (.pruneOrd 8 3))
      (.pruneOrd 7 3))
    (.split 7
      (.split 0
        (.split 3
          (.split 4
            (.leaf 64)
            (.split 6
              (.split 7
                (.split 9
                  (.leaf 0)
                  (.pruneOrd 9 7))
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 3))))
              (.leaf 0)))
          (.split 4
            (.leaf 96)
            (.split 6
              (.leaf 88)
              (.leaf 8))))
        (.split 3
          (.split 6
            (.leaf 8)
            (.leaf 2))
          (.leaf 883)))
      (.split 3
        (.split 7
          (.split 4
            (.leaf 64)
            (.split 6
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))
              (.leaf 32)))
          (.pruneOrd 7 3))
        (.split 8
          (.leaf 3)
          (.split 4
            (.split 8
              (.leaf 32)
              (.pruneOrd 8 4))
            (.split 5
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 5))
              (.split 6
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 6))
                (.leaf 0))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRRLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 false) 6 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 6) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))))) tree_rootLRRLLRL = true := rfl

private def tree_rootLRRLLRR : SWARTree :=
  (.split 3
    (.pruneOrd 0 3)
    (.split 8
      (.split 7
        (.split 1
          (.split 9
            (.leaf 40)
            (.pruneOrd 9 1))
          (.split 2
            (.leaf 0)
            (.split 5
              (.split 0
                (.leaf 0)
                (.pruneOrd 0 5))
              (.split 3
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 3))
                (.split 6
                  (.split 0
                    (.leaf 0)
                    (.pruneOrd 0 6))
                  (.leaf 232))))))
        (.split 0
          (.split 1
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 1))
            (.split 2
              (.leaf 0)
              (.split 5
                (.leaf 160)
                (.leaf 0))))
          (.split 3
            (.pruneOrd 0 3)
            (.split 4
              (.pruneOrd 0 4)
              (.split 5
                (.pruneOrd 0 5)
                (.split 6
                  (.pruneOrd 0 6)
                  (.leaf 3)))))))
      (.split 0
        (.split 3
          (.split 8
            (.split 7
              (.leaf 73)
              (.split 7
                (.leaf 0)
                (.pruneOrd 7 3)))
            (.pruneOrd 8 3))
          (.split 5
            (.split 8
              (.leaf 219)
              (.pruneOrd 8 5))
            (.split 6
              (.split 8
                (.leaf 251)
                (.pruneOrd 8 6))
              (.leaf 179))))
        (.split 3
          (.pruneOrd 0 3)
          (.split 4
            (.pruneOrd 0 4)
            (.split 5
              (.pruneOrd 0 5)
              (.split 6
                (.pruneOrd 0 6)
                (.leaf 130))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRRLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 false) 6 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))))) tree_rootLRRLLRR = true := rfl

private def tree_rootLRRLLR : SWARTree := .split 0 tree_rootLRRLLRL tree_rootLRRLLRR

private lemma ok_rootLRRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 false) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))))) tree_rootLRRLLR = true := by
  unfold tree_rootLRRLLR; exact checkTree_split_ok ok_rootLRRLLRL ok_rootLRRLLRR

private def tree_rootLRRLL : SWARTree := .split 6 tree_rootLRRLLL tree_rootLRRLLR

private lemma ok_rootLRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))) tree_rootLRRLL = true := by
  unfold tree_rootLRRLL; exact checkTree_split_ok ok_rootLRRLLL ok_rootLRRLLR

private def tree_rootLRRLR : SWARTree :=
  (.pruneOrd 9 1)

private lemma ok_rootLRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))) tree_rootLRRLR = true := by
  unfold tree_rootLRRLR; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootLRRL : SWARTree := .split 9 tree_rootLRRLL tree_rootLRRLR

private lemma ok_rootLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))) tree_rootLRRL = true := by
  unfold tree_rootLRRL; exact checkTree_split_ok ok_rootLRRLL ok_rootLRRLR

private def tree_rootLRRRL : SWARTree :=
  (.pruneOrd 1 3)

private lemma ok_rootLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))) tree_rootLRRRL = true := by
  unfold tree_rootLRRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootLRRRRL : SWARTree :=
  (.pruneOrd 1 6)

private lemma ok_rootLRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))))) tree_rootLRRRRL = true := by
  unfold tree_rootLRRRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootLRRRRRL : SWARTree :=
  (.split 9
    (.split 1
      (.split 3
        (.split 4
          (.split 6
            (.split 7
              (.split 9
                (.leaf 0)
                (.pruneOrd 9 7))
              (.split 0
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 3)))
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 3))))
            (.leaf 3))
          (.split 6
            (.split 7
              (.split 9
                (.leaf 0)
                (.pruneOrd 9 7))
              (.split 0
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 3)))
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 3))))
            (.split 7
              (.split 9
                (.leaf 0)
                (.pruneOrd 9 7))
              (.split 0
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 3)))
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 3))))))
        (.split 4
          (.split 6
            (.split 7
              (.split 9
                (.leaf 0)
                (.pruneOrd 9 7))
              (.split 0
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 4)))
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 4))))
            (.leaf 59))
          (.split 6
            (.split 7
              (.split 9
                (.leaf 0)
                (.pruneOrd 9 7))
              (.split 0
                (.split 8
                  (.leaf 0)
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 6)))
                (.split 0
                  (.leaf 0)
                  (.pruneOrd 0 6))))
            (.leaf 59))))
      (.split 3
        (.pruneOrd 1 3)
        (.split 6
          (.pruneOrd 1 6)
          (.split 4
            (.leaf 51)
            (.leaf 0)))))
    (.pruneOrd 9 7))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 true) 6 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))))) tree_rootLRRRRRL = true := rfl

private def tree_rootLRRRRRR : SWARTree :=
  (.split 8
    (.split 0
      (.split 0
        (.leaf 18)
        (.leaf 19))
      (.split 9
        (.split 0
          (.leaf 3)
          (.split 3
            (.pruneOrd 0 3)
            (.split 4
              (.pruneOrd 0 4)
              (.split 5
                (.pruneOrd 0 5)
                (.split 6
                  (.pruneOrd 0 6)
                  (.leaf 0))))))
        (.leaf 1)))
    (.split 1
      (.split 3
        (.split 7
          (.split 8
            (.leaf 19)
            (.pruneOrd 8 3))
          (.pruneOrd 7 3))
        (.split 4
          (.split 8
            (.leaf 115)
            (.pruneOrd 8 4))
          (.split 5
            (.split 8
              (.leaf 3)
              (.pruneOrd 8 5))
            (.split 6
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 6))
              (.leaf 2)))))
      (.split 3
        (.pruneOrd 1 3)
        (.split 6
          (.pruneOrd 1 6)
          (.split 4
            (.split 8
              (.leaf 50)
              (.pruneOrd 8 4))
            (.leaf 168))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 true) 6 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))))) tree_rootLRRRRRR = true := rfl

private def tree_rootLRRRRR : SWARTree := .split 7 tree_rootLRRRRRL tree_rootLRRRRRR

private lemma ok_rootLRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))))) tree_rootLRRRRR = true := by
  unfold tree_rootLRRRRR; exact checkTree_split_ok ok_rootLRRRRRL ok_rootLRRRRRR

private def tree_rootLRRRR : SWARTree := .split 6 tree_rootLRRRRL tree_rootLRRRRR

private lemma ok_rootLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))))) tree_rootLRRRR = true := by
  unfold tree_rootLRRRR; exact checkTree_split_ok ok_rootLRRRRL ok_rootLRRRRR

private def tree_rootLRRR : SWARTree := .split 3 tree_rootLRRRL tree_rootLRRRR

private lemma ok_rootLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))))) tree_rootLRRR = true := by
  unfold tree_rootLRRR; exact checkTree_split_ok ok_rootLRRRL ok_rootLRRRR

private def tree_rootLRR : SWARTree := .split 1 tree_rootLRRL tree_rootLRRR

private lemma ok_rootLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP)))) tree_rootLRR = true := by
  unfold tree_rootLRR; exact checkTree_split_ok ok_rootLRRL ok_rootLRRR

private def tree_rootLR : SWARTree := .split 4 tree_rootLRL tree_rootLRR

private lemma ok_rootLR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 false) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))) tree_rootLR = true := by
  unfold tree_rootLR; exact checkTree_split_ok ok_rootLRL ok_rootLRR

private def tree_rootL : SWARTree := .split 5 tree_rootLL tree_rootLR

private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 2 false) (splitHalf (getAx 2) false (rootP)) tree_rootL = true := by
  unfold tree_rootL; exact checkTree_split_ok ok_rootLL ok_rootLR

private def tree_rootRLLLL : SWARTree :=
  (.split 8
    (.split 5
      (.leaf 5)
      (.leaf 239))
    (.pruneOrd 8 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))) tree_rootRLLLL = true := rfl

private def tree_rootRLLLRL : SWARTree :=
  (.split 8
    (.split 3
      (.split 7
        (.leaf 0)
        (.pruneOrd 7 3))
      (.split 5
        (.leaf 0)
        (.leaf 159)))
    (.pruneOrd 8 6))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))) tree_rootRLLLRL = true := rfl

private def tree_rootRLLLRRL : SWARTree :=
  (.split 7
    (.split 8
      (.leaf 0)
      (.pruneOrd 8 3))
    (.pruneOrd 7 3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))) tree_rootRLLLRRL = true := rfl

private def tree_rootRLLLRRRL : SWARTree :=
  (.split 8
    (.leaf 215)
    (.pruneOrd 8 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))) tree_rootRLLLRRRL = true := rfl

private def tree_rootRLLLRRRRLL : SWARTree :=
  (.split 0
    (.split 3
      (.split 4
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3))))
          (.leaf 4))
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3))))
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3))))))
      (.split 4
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))))
          (.leaf 4))
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 6))))
          (.leaf 60))))
    (.split 3
      (.split 6
        (.split 9
          (.leaf 0)
          (.split 1
            (.pruneOrd 9 1)
            (.split 7
              (.pruneOrd 9 7)
              (.leaf 0))))
        (.split 9
          (.leaf 0)
          (.split 1
            (.pruneOrd 9 1)
            (.split 7
              (.pruneOrd 9 7)
              (.leaf 0)))))
      (.split 4
        (.leaf 116)
        (.split 6
          (.split 9
            (.leaf 0)
            (.split 1
              (.pruneOrd 9 1)
              (.split 7
                (.pruneOrd 9 7)
                (.leaf 0))))
          (.leaf 38)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRRRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 true) 7 false) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRLLLRRRRLL = true := rfl

private def tree_rootRLLLRRRRLR : SWARTree :=
  (.split 3
    (.split 4
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))
        (.leaf 0))
      (.split 0
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3))))
          (.leaf 0))
        (.split 6
          (.split 9
            (.leaf 0)
            (.split 1
              (.pruneOrd 9 1)
              (.split 7
                (.pruneOrd 9 7)
                (.leaf 0))))
          (.leaf 0))))
    (.split 4
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))))
        (.leaf 0))
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 6))))
        (.leaf 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRRRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 true) 7 false) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRLLLRRRRLR = true := rfl

private def tree_rootRLLLRRRRL : SWARTree := .split 2 tree_rootRLLLRRRRLL tree_rootRLLLRRRRLR

private lemma ok_rootRLLLRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRLLLRRRRL = true := by
  unfold tree_rootRLLLRRRRL; exact checkTree_split_ok ok_rootRLLLRRRRLL ok_rootRLLLRRRRLR

private def tree_rootRLLLRRRRR : SWARTree :=
  (.split 2
    (.split 3
      (.split 7
        (.split 4
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3)))
            (.leaf 4))
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3)))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3)))))
        (.pruneOrd 7 3))
      (.split 8
        (.leaf 3)
        (.split 4
          (.split 8
            (.leaf 36)
            (.pruneOrd 8 4))
          (.split 6
            (.split 8
              (.leaf 4)
              (.pruneOrd 8 6))
            (.split 5
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 5))
              (.leaf 4))))))
    (.split 3
      (.split 7
        (.split 4
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3)))
            (.leaf 0))
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 3)))
            (.leaf 0)))
        (.pruneOrd 7 3))
      (.split 4
        (.split 6
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4)))
          (.leaf 256))
        (.split 6
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 6)))
          (.leaf 272)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLLLRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRLLLRRRRR = true := rfl

private def tree_rootRLLLRRRR : SWARTree := .split 7 tree_rootRLLLRRRRL tree_rootRLLLRRRRR

private lemma ok_rootRLLLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))) tree_rootRLLLRRRR = true := by
  unfold tree_rootRLLLRRRR; exact checkTree_split_ok ok_rootRLLLRRRRL ok_rootRLLLRRRRR

private def tree_rootRLLLRRR : SWARTree := .split 5 tree_rootRLLLRRRL tree_rootRLLLRRRR

private lemma ok_rootRLLLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))) tree_rootRLLLRRR = true := by
  unfold tree_rootRLLLRRR; exact checkTree_split_ok ok_rootRLLLRRRL ok_rootRLLLRRRR

private def tree_rootRLLLRR : SWARTree := .split 3 tree_rootRLLLRRL tree_rootRLLLRRR

private lemma ok_rootRLLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))) tree_rootRLLLRR = true := by
  unfold tree_rootRLLLRR; exact checkTree_split_ok ok_rootRLLLRRL ok_rootRLLLRRR

private def tree_rootRLLLR : SWARTree := .split 6 tree_rootRLLLRL tree_rootRLLLRR

private lemma ok_rootRLLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))) tree_rootRLLLR = true := by
  unfold tree_rootRLLLR; exact checkTree_split_ok ok_rootRLLLRL ok_rootRLLLRR

private def tree_rootRLLL : SWARTree := .split 4 tree_rootRLLLL tree_rootRLLLR

private lemma ok_rootRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))) tree_rootRLLL = true := by
  unfold tree_rootRLLL; exact checkTree_split_ok ok_rootRLLLL ok_rootRLLLR

private def tree_rootRLLR : SWARTree :=
  (.pruneOrd 9 1)

private lemma ok_rootRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))) tree_rootRLLR = true := by
  unfold tree_rootRLLR; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRLL : SWARTree := .split 9 tree_rootRLLL tree_rootRLLR

private lemma ok_rootRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))) tree_rootRLL = true := by
  unfold tree_rootRLL; exact checkTree_split_ok ok_rootRLLL ok_rootRLLR

private def tree_rootRLRL : SWARTree :=
  (.pruneOrd 1 3)

private lemma ok_rootRLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))) tree_rootRLRL = true := by
  unfold tree_rootRLRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRLRRL : SWARTree :=
  (.pruneOrd 1 6)

private lemma ok_rootRLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))) tree_rootRLRRL = true := by
  unfold tree_rootRLRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRLRRRL : SWARTree :=
  (.split 8
    (.split 9
      (.split 5
        (.leaf 3)
        (.split 7
          (.leaf 0)
          (.leaf 3)))
      (.pruneOrd 9 4))
    (.pruneOrd 8 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))) tree_rootRLRRRL = true := rfl

private def tree_rootRLRRRRL : SWARTree :=
  (.split 8
    (.split 9
      (.split 0
        (.split 7
          (.leaf 0)
          (.leaf 18))
        (.split 5
          (.pruneOrd 0 5)
          (.split 7
            (.leaf 0)
            (.leaf 19))))
      (.pruneOrd 9 5))
    (.pruneOrd 8 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))) tree_rootRLRRRRL = true := rfl

private def tree_rootRLRRRRRLLLL : SWARTree :=
  (.split 3
    (.split 4
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3)))))
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))))
    (.split 4
      (.split 5
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))))
          (.leaf 2))
        (.split 6
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))))
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))))))
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 6))))
        (.split 5
          (.leaf 2)
          (.split 7
            (.split 9
              (.leaf 0)
              (.pruneOrd 9 7))
            (.split 8
              (.leaf 0)
              (.split 1
                (.split 2
                  (.leaf 2)
                  (.leaf 0))
                (.leaf 4))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRRRLLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 false) 1 false) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 1) false (splitHalf (getAx 9) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))))) tree_rootRLRRRRRLLLL = true := rfl

private def tree_rootRLRRRRRLLLR : SWARTree :=
  (.split 3
    (.split 4
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))
        (.leaf 0))
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 3))))
        (.leaf 10)))
    (.split 4
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))))
        (.leaf 0))
      (.split 6
        (.split 7
          (.split 9
            (.leaf 0)
            (.pruneOrd 9 7))
          (.split 8
            (.leaf 0)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 6))))
        (.leaf 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRRRLLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 false) 1 false) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 1) false (splitHalf (getAx 9) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))))) tree_rootRLRRRRRLLLR = true := rfl

private def tree_rootRLRRRRRLLL : SWARTree := .split 2 tree_rootRLRRRRRLLLL tree_rootRLRRRRRLLLR

private lemma ok_rootRLRRRRRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 false) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 9) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRLRRRRRLLL = true := by
  unfold tree_rootRLRRRRRLLL; exact checkTree_split_ok ok_rootRLRRRRRLLLL ok_rootRLRRRRRLLLR

private def tree_rootRLRRRRRLLR : SWARTree :=
  (.split 3
    (.pruneOrd 1 3)
    (.split 6
      (.pruneOrd 1 6)
      (.split 2
        (.split 4
          (.split 5
            (.leaf 0)
            (.leaf 4))
          (.leaf 4))
        (.leaf 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRRRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 false) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 9) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRLRRRRRLLR = true := rfl

private def tree_rootRLRRRRRLL : SWARTree := .split 1 tree_rootRLRRRRRLLL tree_rootRLRRRRRLLR

private lemma ok_rootRLRRRRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRLRRRRRLL = true := by
  unfold tree_rootRLRRRRRLL; exact checkTree_split_ok ok_rootRLRRRRRLLL ok_rootRLRRRRRLLR

private def tree_rootRLRRRRRLR : SWARTree :=
  (.pruneOrd 9 7)

private lemma ok_rootRLRRRRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRLRRRRRLR = true := by
  unfold tree_rootRLRRRRRLR; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRLRRRRRL : SWARTree := .split 9 tree_rootRLRRRRRLL tree_rootRLRRRRRLR

private lemma ok_rootRLRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))) tree_rootRLRRRRRL = true := by
  unfold tree_rootRLRRRRRL; exact checkTree_split_ok ok_rootRLRRRRRLL ok_rootRLRRRRRLR

private def tree_rootRLRRRRRR : SWARTree :=
  (.split 1
    (.split 2
      (.split 3
        (.split 7
          (.split 4
            (.split 6
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3))))
            (.split 6
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))))
          (.pruneOrd 7 3))
        (.split 8
          (.leaf 279)
          (.split 4
            (.split 8
              (.split 5
                (.leaf 246)
                (.leaf 70))
              (.pruneOrd 8 4))
            (.split 5
              (.split 8
                (.leaf 198)
                (.pruneOrd 8 5))
              (.split 6
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 6))
                (.split 9
                  (.split 1
                    (.split 2
                      (.leaf 2)
                      (.leaf 0))
                    (.leaf 4))
                  (.split 9
                    (.leaf 0)
                    (.pruneOrd 9 1))))))))
      (.split 3
        (.split 7
          (.split 4
            (.split 6
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))
              (.leaf 0))
            (.split 6
              (.split 8
                (.leaf 0)
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 3)))
              (.leaf 10)))
          (.pruneOrd 7 3))
        (.split 4
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4)))
            (.leaf 306))
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 6)))
            (.leaf 274)))))
    (.split 3
      (.pruneOrd 1 3)
      (.split 6
        (.pruneOrd 1 6)
        (.split 8
          (.leaf 277)
          (.split 2
            (.split 4
              (.split 8
                (.leaf 182)
                (.pruneOrd 8 4))
              (.leaf 172))
            (.leaf 16))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))))) tree_rootRLRRRRRR = true := rfl

private def tree_rootRLRRRRR : SWARTree := .split 7 tree_rootRLRRRRRL tree_rootRLRRRRRR

private lemma ok_rootRLRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))))) tree_rootRLRRRRR = true := by
  unfold tree_rootRLRRRRR; exact checkTree_split_ok ok_rootRLRRRRRL ok_rootRLRRRRRR

private def tree_rootRLRRRR : SWARTree := .split 5 tree_rootRLRRRRL tree_rootRLRRRRR

private lemma ok_rootRLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))))) tree_rootRLRRRR = true := by
  unfold tree_rootRLRRRR; exact checkTree_split_ok ok_rootRLRRRRL ok_rootRLRRRRR

private def tree_rootRLRRR : SWARTree := .split 4 tree_rootRLRRRL tree_rootRLRRRR

private lemma ok_rootRLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))))) tree_rootRLRRR = true := by
  unfold tree_rootRLRRR; exact checkTree_split_ok ok_rootRLRRRL ok_rootRLRRRR

private def tree_rootRLRR : SWARTree := .split 6 tree_rootRLRRL tree_rootRLRRR

private lemma ok_rootRLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))))) tree_rootRLRR = true := by
  unfold tree_rootRLRR; exact checkTree_split_ok ok_rootRLRRL ok_rootRLRRR

private def tree_rootRLR : SWARTree := .split 3 tree_rootRLRL tree_rootRLRR

private lemma ok_rootRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 0 false) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP)))) tree_rootRLR = true := by
  unfold tree_rootRLR; exact checkTree_split_ok ok_rootRLRL ok_rootRLRR

private def tree_rootRL : SWARTree := .split 1 tree_rootRLL tree_rootRLR

private lemma ok_rootRL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 2) true (rootP))) tree_rootRL = true := by
  unfold tree_rootRL; exact checkTree_split_ok ok_rootRLL ok_rootRLR

private def tree_rootRR : SWARTree :=
  (.split 3
    (.pruneOrd 0 3)
    (.split 4
      (.pruneOrd 0 4)
      (.split 5
        (.pruneOrd 0 5)
        (.split 6
          (.pruneOrd 0 6)
          (.split 7
            (.split 9
              (.split 8
                (.split 1
                  (.split 1
                    (.split 9
                      (.leaf 40)
                      (.pruneOrd 9 1))
                    (.split 5
                      (.split 0
                        (.leaf 4)
                        (.pruneOrd 0 5))
                      (.split 3
                        (.split 0
                          (.leaf 5)
                          (.pruneOrd 0 3))
                        (.split 6
                          (.split 0
                            (.leaf 0)
                            (.pruneOrd 0 6))
                          (.leaf 232)))))
                  (.leaf 40))
                (.split 0
                  (.split 1
                    (.split 2
                      (.split 3
                        (.split 8
                          (.split 6
                            (.split 9
                              (.leaf 0)
                              (.split 1
                                (.pruneOrd 9 1)
                                (.split 7
                                  (.pruneOrd 9 7)
                                  (.leaf 0))))
                            (.leaf 1))
                          (.pruneOrd 8 3))
                        (.split 4
                          (.split 8
                            (.leaf 37)
                            (.pruneOrd 8 4))
                          (.split 5
                            (.split 8
                              (.leaf 1)
                              (.pruneOrd 8 5))
                            (.split 6
                              (.split 8
                                (.leaf 1)
                                (.pruneOrd 8 6))
                              (.split 8
                                (.leaf 0)
                                (.leaf 1))))))
                      (.split 3
                        (.split 8
                          (.leaf 9)
                          (.pruneOrd 8 3))
                        (.split 4
                          (.split 8
                            (.leaf 0)
                            (.pruneOrd 8 4))
                          (.leaf 121))))
                    (.leaf 4))
                  (.split 3
                    (.pruneOrd 0 3)
                    (.split 4
                      (.pruneOrd 0 4)
                      (.split 5
                        (.pruneOrd 0 5)
                        (.split 6
                          (.pruneOrd 0 6)
                          (.leaf 262)))))))
              (.pruneOrd 9 7))
            (.split 9
              (.split 1
                (.split 0
                  (.split 1
                    (.split 9
                      (.leaf 0)
                      (.pruneOrd 9 1))
                    (.split 2
                      (.split 5
                        (.leaf 160)
                        (.leaf 1))
                      (.leaf 0)))
                  (.split 3
                    (.pruneOrd 0 3)
                    (.split 4
                      (.pruneOrd 0 4)
                      (.split 5
                        (.pruneOrd 0 5)
                        (.split 6
                          (.pruneOrd 0 6)
                          (.leaf 3))))))
                (.split 0
                  (.split 8
                    (.leaf 55)
                    (.leaf 2))
                  (.split 3
                    (.pruneOrd 0 3)
                    (.split 4
                      (.pruneOrd 0 4)
                      (.split 5
                        (.pruneOrd 0 5)
                        (.split 6
                          (.pruneOrd 0 6)
                          (.leaf 0)))))))
              (.split 1
                (.pruneOrd 9 1)
                (.leaf 1))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 2) true (rootP))) tree_rootRR = true := rfl

private def tree_rootR : SWARTree := .split 0 tree_rootRL tree_rootRR

private lemma ok_rootR : checkTree ordsList tipsList (boxHalf (rootBox) 2 true) (splitHalf (getAx 2) true (rootP)) tree_rootR = true := by
  unfold tree_rootR; exact checkTree_split_ok ok_rootRL ok_rootRR

private def tree_root : SWARTree := .split 2 tree_rootL tree_rootR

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
  have hd_0_3 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_0_4 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_0_6 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_0_7 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_1_3 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_1_7 : (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_8_3 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_9_3 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_9_4 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_9_6 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_9_7 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  have hd_10_1 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[11]'(by decide)) (List.getElem_mem _)
  have hd_10_4 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[12]'(by decide)) (List.getElem_mem _)
  have hd_10_6 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 6 : ℝ) :=
    hdir (directOrdSteps[13]'(by decide)) (List.getElem_mem _)
  have hd_10_8 : (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 8 : ℝ) :=
    hdir (directOrdSteps[14]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_0_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_0_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_0_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_0_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_1_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 1 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_1_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_8_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 3 : ℝ)
    exact hd_9_3
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_9_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_9_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_9_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_10_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_10_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 6 : ℝ)
    exact hd_10_6
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 10 : ℝ) ≤ (qEff flip S.F 8 : ℝ)
    exact hd_10_8

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR03
