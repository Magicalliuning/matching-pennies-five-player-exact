import ElevenMask

/-! Analytic SWAR certificate #2 (`G1`, `code = 61330`):
    323 leaves, 158 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR02
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 1
def codeVal : ℕ := 61330
def mVec : Fin 7 → ℕ := ![1, 14, 14, 232, 1, 1, 254]
def siVal : Fin 11 := 5
def sjVal : Fin 11 := 8
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(3, 0), (3, 1), (3, 7), (3, 9), (6, 0), (6, 1), (6, 4), (6, 9), (8, 0), (8, 1), (8, 4), (8, 7), (8, 9)]

def tipsList : List (Idx × Idx × Bool) := []

def directOrdSteps : List OrdStep := [
  { si := 2, sj := 5, u := 3, l := 0, h1 := true, t1 := false, P := (.merge 0 6 (.wire 4 4 24 513 161 296 530) (.wire 4 4 24 96 96 264 530) (.wire 4 4 24 576 224 296 530) (.wire 0 0 0 0 0 0 0) (.wire 4 4 24 160 160 530 777)) },
  { si := 2, sj := 5, u := 3, l := 1, h1 := true, t1 := false, P := (.merge 1 4 (.wire 4 4 10 514 224 296 577) (.wire 4 4 24 24 96 288 577) (.wire 4 4 24 528 224 296 577) (.wire 0 0 0 0 0 0 0) (.wire 4 4 8 8 224 577 802)) },
  { si := 2, sj := 5, u := 3, l := 7, h1 := false, t1 := true, P := (.wire 4 4 80 530 577 424 424) },
  { si := 5, sj := 9, u := 3, l := 10, h1 := true, t1 := false, P := (.merge 5 9 (.wire 24 40 48 7 7 448 448) (.wire 24 72 192 260 260 530 641) (.wire 4 4 8 8 16 16 448) (.wire 24 40 48 192 192 7 7) (.wire 18 18 129 129 104 292 332)) },
  { si := 2, sj := 8, u := 6, l := 0, h1 := true, t1 := false, P := (.merge 0 7 (.wire 4 4 65 513 56 328 530) (.wire 4 4 24 192 192 264 530) (.wire 4 4 192 640 56 328 530) (.wire 0 0 0 0 0 0 0) (.wire 4 4 64 64 56 530 777)) },
  { si := 2, sj := 8, u := 6, l := 1, h1 := true, t1 := false, P := (.merge 1 4 (.wire 4 4 192 514 42 328 641) (.wire 4 4 24 24 192 320 641) (.wire 4 4 192 528 56 328 641) (.wire 0 0 0 0 0 0 0) (.wire 4 4 40 40 192 641 834)) },
  { si := 2, sj := 8, u := 6, l := 4, h1 := false, t1 := true, P := (.wire 4 4 144 530 641 360 360) },
  { si := 8, sj := 9, u := 6, l := 10, h1 := true, t1 := false, P := (.merge 8 9 (.wire 192 320 384 7 7 56 56) (.wire 24 36 36 72 192 530 641) (.wire 4 4 64 64 128 128 56) (.wire 24 24 192 320 384 7 7) (.wire 18 18 129 129 292 328 108)) },
  { si := 3, sj := 5, u := 9, l := 0, h1 := true, t1 := false, P := (.wire 12 260 264 224 224 530 530) },
  { si := 4, sj := 5, u := 9, l := 1, h1 := true, t1 := false, P := (.merge 0 1 (.wire 16 16 5 260 224 296 577) (.wire 0 0 0 0 0 0 0) (.wire 16 16 260 576 576 296 46) (.wire 16 16 40 40 260 260 577) (.wire 16 16 5 260 224 296 577)) },
  { si := 7, sj := 8, u := 9, l := 4, h1 := false, t1 := true, P := (.wire 128 128 20 7 530 360 360) },
  { si := 4, sj := 5, u := 9, l := 7, h1 := false, t1 := true, P := (.wire 16 16 68 7 577 424 424) },
  { si := 4, sj := 5, u := 9, l := 10, h1 := true, t1 := false, P := (.merge 0 3 (.wire 16 16 257 260 7 224 224) (.wire 0 0 0 0 0 0 0) (.wire 16 16 6 6 224 296 840) (.wire 16 16 96 260 288 7 577) (.wire 16 16 256 256 7 7 224)) }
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

private def tree_rootLLLL : SWARTree :=
  (.split 6
    (.split 8
      (.leaf 130)
      (.pruneOrd 8 4))
    (.pruneOrd 6 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))) tree_rootLLLL = true := rfl

private def tree_rootLLLRLL : SWARTree :=
  (.split 8
    (.leaf 0)
    (.pruneOrd 8 9))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))) tree_rootLLLRLL = true := rfl

private def tree_rootLLLRLRL : SWARTree :=
  (.leaf 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))) tree_rootLLLRLRL = true := rfl

private def tree_rootLLLRLRRL : SWARTree :=
  (.split 5
    (.leaf 195)
    (.split 6
      (.leaf 131)
      (.split 0
        (.split 0
          (.pruneOrd 6 0)
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 0)))
        (.split 1
          (.split 1
            (.pruneOrd 6 1)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 1)))
          (.split 7
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 7))
            (.split 8
              (.leaf 0)
              (.split 2
                (.leaf 0)
                (.split 5
                  (.leaf 64)
                  (.leaf 64)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))) tree_rootLLLRLRRL = true := rfl

private def tree_rootLLLRLRRRL : SWARTree :=
  (.split 6
    (.leaf 131)
    (.split 0
      (.split 0
        (.pruneOrd 3 0)
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0)))
      (.split 1
        (.split 1
          (.pruneOrd 3 1)
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1)))
        (.split 7
          (.split 7
            (.pruneOrd 3 7)
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 7)))
          (.split 8
            (.leaf 0)
            (.split 2
              (.leaf 0)
              (.split 3
                (.leaf 64)
                (.leaf 64))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))) tree_rootLLLRLRRRL = true := rfl

private def tree_rootLLLRLRRRRL : SWARTree :=
  (.split 0
    (.split 0
      (.pruneOrd 3 0)
      (.split 8
        (.leaf 0)
        (.pruneOrd 8 0)))
    (.split 1
      (.split 1
        (.pruneOrd 3 1)
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 1)))
      (.split 7
        (.split 7
          (.pruneOrd 3 7)
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 7)))
        (.split 8
          (.leaf 0)
          (.split 2
            (.leaf 0)
            (.split 3
              (.leaf 32)
              (.leaf 32)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))) tree_rootLLLRLRRRRL = true := rfl

private def tree_rootLLLRLRRRRRL : SWARTree :=
  (.split 0
    (.pruneOrd 3 0)
    (.split 8
      (.leaf 0)
      (.pruneOrd 8 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))) tree_rootLLLRLRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRL : SWARTree :=
  (.split 1
    (.pruneOrd 3 1)
    (.split 8
      (.leaf 0)
      (.pruneOrd 8 1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))) tree_rootLLLRLRRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRRL : SWARTree :=
  (.split 7
    (.pruneOrd 3 7)
    (.split 8
      (.leaf 0)
      (.pruneOrd 8 7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))))) tree_rootLLLRLRRRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRRRL : SWARTree :=
  (.leaf 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 false) (splitHalf (getAx 8) false (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))))) tree_rootLLLRLRRRRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRRRRL : SWARTree :=
  (.split 3
    (.leaf 32)
    (.leaf 32))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 true) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))))))) tree_rootLLLRLRRRRRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRRRRRL : SWARTree :=
  (.split 5
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0)))))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0))))))))
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0)))))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 true) 2 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 2) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))))))) tree_rootLLLRLRRRRRRRRRRL = true := rfl

private def tree_rootLLLRLRRRRRRRRRRR : SWARTree :=
  (.split 5
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0)))))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0))))))))
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 4
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 4))
            (.split 7
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 7))
              (.split 8
                (.leaf 0)
                (.split 9
                  (.pruneOrd 8 9)
                  (.leaf 0)))))))
      (.leaf 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRLRRRRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 true) 2 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))))))) tree_rootLLLRLRRRRRRRRRRR = true := rfl

private def tree_rootLLLRLRRRRRRRRRR : SWARTree := .split 3 tree_rootLLLRLRRRRRRRRRRL tree_rootLLLRLRRRRRRRRRRR

private lemma ok_rootLLLRLRRRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 true) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))))))) tree_rootLLLRLRRRRRRRRRR = true := by
  unfold tree_rootLLLRLRRRRRRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRRRRRRL ok_rootLLLRLRRRRRRRRRRR

private def tree_rootLLLRLRRRRRRRRR : SWARTree := .split 2 tree_rootLLLRLRRRRRRRRRL tree_rootLLLRLRRRRRRRRRR

private lemma ok_rootLLLRLRRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) 8 true) (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))))) tree_rootLLLRLRRRRRRRRR = true := by
  unfold tree_rootLLLRLRRRRRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRRRRRL ok_rootLLLRLRRRRRRRRRR

private def tree_rootLLLRLRRRRRRRR : SWARTree := .split 8 tree_rootLLLRLRRRRRRRRL tree_rootLLLRLRRRRRRRRR

private lemma ok_rootLLLRLRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))))) tree_rootLLLRLRRRRRRRR = true := by
  unfold tree_rootLLLRLRRRRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRRRRL ok_rootLLLRLRRRRRRRRR

private def tree_rootLLLRLRRRRRRR : SWARTree := .split 7 tree_rootLLLRLRRRRRRRL tree_rootLLLRLRRRRRRRR

private lemma ok_rootLLLRLRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))))) tree_rootLLLRLRRRRRRR = true := by
  unfold tree_rootLLLRLRRRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRRRL ok_rootLLLRLRRRRRRRR

private def tree_rootLLLRLRRRRRR : SWARTree := .split 1 tree_rootLLLRLRRRRRRL tree_rootLLLRLRRRRRRR

private lemma ok_rootLLLRLRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))))) tree_rootLLLRLRRRRRR = true := by
  unfold tree_rootLLLRLRRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRRL ok_rootLLLRLRRRRRRR

private def tree_rootLLLRLRRRRR : SWARTree := .split 0 tree_rootLLLRLRRRRRL tree_rootLLLRLRRRRRR

private lemma ok_rootLLLRLRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))))) tree_rootLLLRLRRRRR = true := by
  unfold tree_rootLLLRLRRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRRL ok_rootLLLRLRRRRRR

private def tree_rootLLLRLRRRR : SWARTree := .split 6 tree_rootLLLRLRRRRL tree_rootLLLRLRRRRR

private lemma ok_rootLLLRLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))))) tree_rootLLLRLRRRR = true := by
  unfold tree_rootLLLRLRRRR; exact checkTree_split_ok ok_rootLLLRLRRRRL ok_rootLLLRLRRRRR

private def tree_rootLLLRLRRR : SWARTree := .split 5 tree_rootLLLRLRRRL tree_rootLLLRLRRRR

private lemma ok_rootLLLRLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))))) tree_rootLLLRLRRR = true := by
  unfold tree_rootLLLRLRRR; exact checkTree_split_ok ok_rootLLLRLRRRL ok_rootLLLRLRRRR

private def tree_rootLLLRLRR : SWARTree := .split 3 tree_rootLLLRLRRL tree_rootLLLRLRRR

private lemma ok_rootLLLRLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))))) tree_rootLLLRLRR = true := by
  unfold tree_rootLLLRLRR; exact checkTree_split_ok ok_rootLLLRLRRL ok_rootLLLRLRRR

private def tree_rootLLLRLR : SWARTree := .split 2 tree_rootLLLRLRL tree_rootLLLRLRR

private lemma ok_rootLLLRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))))) tree_rootLLLRLR = true := by
  unfold tree_rootLLLRLR; exact checkTree_split_ok ok_rootLLLRLRL ok_rootLLLRLRR

private def tree_rootLLLRL : SWARTree := .split 9 tree_rootLLLRLL tree_rootLLLRLR

private lemma ok_rootLLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))) tree_rootLLLRL = true := by
  unfold tree_rootLLLRL; exact checkTree_split_ok ok_rootLLLRLL ok_rootLLLRLR

private def tree_rootLLLRR : SWARTree :=
  (.split 0
    (.pruneOrd 6 0)
    (.split 1
      (.pruneOrd 6 1)
      (.split 9
        (.pruneOrd 6 9)
        (.split 7
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 7))
          (.split 2
            (.leaf 0)
            (.split 3
              (.leaf 50)
              (.split 5
                (.leaf 0)
                (.leaf 10))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))))) tree_rootLLLRR = true := rfl

private def tree_rootLLLR : SWARTree := .split 6 tree_rootLLLRL tree_rootLLLRR

private lemma ok_rootLLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))))) tree_rootLLLR = true := by
  unfold tree_rootLLLR; exact checkTree_split_ok ok_rootLLLRL ok_rootLLLRR

private def tree_rootLLL : SWARTree := .split 4 tree_rootLLLL tree_rootLLLR

private lemma ok_rootLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))) tree_rootLLL = true := by
  unfold tree_rootLLL; exact checkTree_split_ok ok_rootLLLL ok_rootLLLR

private def tree_rootLLR : SWARTree :=
  (.split 0
    (.pruneOrd 3 0)
    (.split 1
      (.pruneOrd 3 1)
      (.split 7
        (.pruneOrd 3 7)
        (.split 9
          (.pruneOrd 3 9)
          (.split 4
            (.split 6
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.pruneOrd 6 4))
            (.split 6
              (.split 2
                (.leaf 0)
                (.split 5
                  (.leaf 65)
                  (.split 6
                    (.leaf 129)
                    (.leaf 33))))
              (.leaf 32)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 false) 5 false) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP)))) tree_rootLLR = true := rfl

private def tree_rootLL : SWARTree := .split 3 tree_rootLLL tree_rootLLR

private lemma ok_rootLL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 false) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 2) false (rootP))) tree_rootLL = true := by
  unfold tree_rootLL; exact checkTree_split_ok ok_rootLLL ok_rootLLR

private def tree_rootLR : SWARTree :=
  (.split 3
    (.split 4
      (.split 6
        (.split 8
          (.leaf 162)
          (.pruneOrd 8 4))
        (.pruneOrd 6 4))
      (.split 6
        (.split 9
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 9))
          (.split 7
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 7))
            (.split 2
              (.leaf 0)
              (.split 3
                (.leaf 65)
                (.split 6
                  (.leaf 1)
                  (.leaf 265))))))
        (.split 0
          (.pruneOrd 6 0)
          (.split 1
            (.pruneOrd 6 1)
            (.split 9
              (.pruneOrd 6 9)
              (.split 7
                (.split 8
                  (.leaf 8)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 8)
                  (.leaf 72))))))))
    (.split 0
      (.pruneOrd 3 0)
      (.split 1
        (.pruneOrd 3 1)
        (.split 7
          (.pruneOrd 3 7)
          (.split 9
            (.pruneOrd 3 9)
            (.split 4
              (.split 6
                (.split 8
                  (.leaf 64)
                  (.pruneOrd 8 4))
                (.pruneOrd 6 4))
              (.split 8
                (.split 6
                  (.leaf 64)
                  (.leaf 8))
                (.split 6
                  (.leaf 72)
                  (.leaf 0)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootLR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 false) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 2) false (rootP))) tree_rootLR = true := rfl

private def tree_rootL : SWARTree := .split 5 tree_rootLL tree_rootLR

private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 2 false) (splitHalf (getAx 2) false (rootP)) tree_rootL = true := by
  unfold tree_rootL; exact checkTree_split_ok ok_rootLL ok_rootLR

private def tree_rootRL : SWARTree :=
  (.split 3
    (.split 6
      (.split 8
        (.split 5
          (.leaf 701)
          (.leaf 157))
        (.pruneOrd 8 1))
      (.pruneOrd 6 1))
    (.pruneOrd 3 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 true) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 2) true (rootP))) tree_rootRL = true := rfl

private def tree_rootRRL : SWARTree :=
  (.split 3
    (.split 6
      (.split 8
        (.split 4
          (.leaf 38)
          (.leaf 574))
        (.pruneOrd 8 0))
      (.pruneOrd 6 0))
    (.pruneOrd 3 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))) tree_rootRRL = true := rfl

private def tree_rootRRRLLLL : SWARTree :=
  (.split 8
    (.leaf 134)
    (.pruneOrd 8 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLLLL = true := rfl

private def tree_rootRRRLLLRL : SWARTree :=
  (.split 8
    (.leaf 0)
    (.pruneOrd 8 9))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLLLRL = true := rfl

private def tree_rootRRRLLLRRL : SWARTree :=
  (.split 5
    (.leaf 471)
    (.split 6
      (.leaf 182)
      (.split 7
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 7))
        (.split 8
          (.leaf 0)
          (.split 5
            (.leaf 64)
            (.leaf 64))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRRRLLLRRL = true := rfl

private def tree_rootRRRLLLRRRL : SWARTree :=
  (.split 7
    (.pruneOrd 3 7)
    (.split 8
      (.leaf 0)
      (.pruneOrd 8 7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRRRLLLRRRL = true := rfl

private def tree_rootRRRLLLRRRRL : SWARTree :=
  (.split 6
    (.leaf 1)
    (.split 8
      (.leaf 0)
      (.split 3
        (.leaf 64)
        (.leaf 64))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))))) tree_rootRRRLLLRRRRL = true := rfl

private def tree_rootRRRLLLRRRRRL : SWARTree :=
  (.split 8
    (.leaf 0)
    (.split 3
      (.leaf 32)
      (.leaf 32)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))))) tree_rootRRRLLLRRRRRL = true := rfl

private def tree_rootRRRLLLRRRRRRL : SWARTree :=
  (.leaf 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 true) 8 false) (splitHalf (getAx 8) false (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))))))) tree_rootRRRLLLRRRRRRL = true := rfl

private def tree_rootRRRLLLRRRRRRRL : SWARTree :=
  (.split 5
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0)))))
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 true) 8 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 8) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))))))) tree_rootRRRLLLRRRRRRRL = true := rfl

private def tree_rootRRRLLLRRRRRRRR : SWARTree :=
  (.split 5
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0))))
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0)))))
    (.split 6
      (.split 0
        (.split 8
          (.leaf 0)
          (.pruneOrd 8 0))
        (.split 1
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 1))
          (.split 2
            (.split 4
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.split 7
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 7))
                (.split 8
                  (.leaf 0)
                  (.split 9
                    (.pruneOrd 8 9)
                    (.leaf 0)))))
            (.leaf 0))))
      (.leaf 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLLRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 true) 8 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 8) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))))))) tree_rootRRRLLLRRRRRRRR = true := rfl

private def tree_rootRRRLLLRRRRRRR : SWARTree := .split 3 tree_rootRRRLLLRRRRRRRL tree_rootRRRLLLRRRRRRRR

private lemma ok_rootRRRLLLRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 true) 8 true) (splitHalf (getAx 8) true (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))))))) tree_rootRRRLLLRRRRRRR = true := by
  unfold tree_rootRRRLLLRRRRRRR; exact checkTree_split_ok ok_rootRRRLLLRRRRRRRL ok_rootRRRLLLRRRRRRRR

private def tree_rootRRRLLLRRRRRR : SWARTree := .split 8 tree_rootRRRLLLRRRRRRL tree_rootRRRLLLRRRRRRR

private lemma ok_rootRRRLLLRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))))) tree_rootRRRLLLRRRRRR = true := by
  unfold tree_rootRRRLLLRRRRRR; exact checkTree_split_ok ok_rootRRRLLLRRRRRRL ok_rootRRRLLLRRRRRRR

private def tree_rootRRRLLLRRRRR : SWARTree := .split 6 tree_rootRRRLLLRRRRRL tree_rootRRRLLLRRRRRR

private lemma ok_rootRRRLLLRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))))) tree_rootRRRLLLRRRRR = true := by
  unfold tree_rootRRRLLLRRRRR; exact checkTree_split_ok ok_rootRRRLLLRRRRRL ok_rootRRRLLLRRRRRR

private def tree_rootRRRLLLRRRR : SWARTree := .split 5 tree_rootRRRLLLRRRRL tree_rootRRRLLLRRRRR

private lemma ok_rootRRRLLLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))))) tree_rootRRRLLLRRRR = true := by
  unfold tree_rootRRRLLLRRRR; exact checkTree_split_ok ok_rootRRRLLLRRRRL ok_rootRRRLLLRRRRR

private def tree_rootRRRLLLRRR : SWARTree := .split 7 tree_rootRRRLLLRRRL tree_rootRRRLLLRRRR

private lemma ok_rootRRRLLLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRRRLLLRRR = true := by
  unfold tree_rootRRRLLLRRR; exact checkTree_split_ok ok_rootRRRLLLRRRL ok_rootRRRLLLRRRR

private def tree_rootRRRLLLRR : SWARTree := .split 3 tree_rootRRRLLLRRL tree_rootRRRLLLRRR

private lemma ok_rootRRRLLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLLLRR = true := by
  unfold tree_rootRRRLLLRR; exact checkTree_split_ok ok_rootRRRLLLRRL ok_rootRRRLLLRRR

private def tree_rootRRRLLLR : SWARTree := .split 9 tree_rootRRRLLLRL tree_rootRRRLLLRR

private lemma ok_rootRRRLLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLLLR = true := by
  unfold tree_rootRRRLLLR; exact checkTree_split_ok ok_rootRRRLLLRL ok_rootRRRLLLRR

private def tree_rootRRRLLL : SWARTree := .split 4 tree_rootRRRLLLL tree_rootRRRLLLR

private lemma ok_rootRRRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))) tree_rootRRRLLL = true := by
  unfold tree_rootRRRLLL; exact checkTree_split_ok ok_rootRRRLLLL ok_rootRRRLLLR

private def tree_rootRRRLLRL : SWARTree :=
  (.pruneOrd 6 4)

private lemma ok_rootRRRLLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLLRL = true := by
  unfold tree_rootRRRLLRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRRRLLRRL : SWARTree :=
  (.pruneOrd 6 9)

private lemma ok_rootRRRLLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 true) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLLRRL = true := by
  unfold tree_rootRRRLLRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRRRLLRRRL : SWARTree :=
  (.split 8
    (.split 3
      (.split 5
        (.leaf 256)
        (.split 7
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 7))
          (.split 8
            (.leaf 0)
            (.split 5
              (.leaf 256)
              (.leaf 256)))))
      (.split 7
        (.pruneOrd 3 7)
        (.split 5
          (.split 8
            (.leaf 0)
            (.split 3
              (.leaf 256)
              (.split 7
                (.pruneOrd 3 7)
                (.leaf 256))))
          (.split 8
            (.split 3
              (.leaf 32)
              (.split 7
                (.pruneOrd 3 7)
                (.leaf 32)))
            (.split 3
              (.split 5
                (.split 7
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 7))
                  (.split 8
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0)))
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0)))))
                (.split 7
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 7))
                  (.split 8
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0)))
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0))))))
              (.split 7
                (.pruneOrd 3 7)
                (.split 5
                  (.split 8
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0)))
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0))))
                  (.split 8
                    (.split 0
                      (.split 6
                        (.leaf 0)
                        (.pruneOrd 6 0))
                      (.split 1
                        (.split 6
                          (.leaf 0)
                          (.pruneOrd 6 1))
                        (.leaf 0)))
                    (.leaf 0)))))))))
    (.pruneOrd 8 7))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 true) 9 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRRRLLRRRL = true := rfl

private def tree_rootRRRLLRRRR : SWARTree :=
  (.split 8
    (.split 3
      (.split 5
        (.leaf 256)
        (.split 8
          (.leaf 0)
          (.split 5
            (.leaf 256)
            (.leaf 256))))
      (.split 5
        (.split 8
          (.leaf 0)
          (.split 3
            (.leaf 256)
            (.leaf 256)))
        (.split 8
          (.split 3
            (.leaf 32)
            (.leaf 32))
          (.split 3
            (.split 5
              (.split 8
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0)))
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0))))
              (.split 8
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0)))
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0)))))
            (.split 5
              (.split 8
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0)))
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0))))
              (.split 8
                (.split 0
                  (.split 6
                    (.leaf 0)
                    (.pruneOrd 6 0))
                  (.split 1
                    (.split 6
                      (.leaf 0)
                      (.pruneOrd 6 1))
                    (.leaf 0)))
                (.leaf 0)))))))
    (.split 3
      (.leaf 32)
      (.split 5
        (.leaf 0)
        (.leaf 8))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 true) 9 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))))) tree_rootRRRLLRRRR = true := rfl

private def tree_rootRRRLLRRR : SWARTree := .split 7 tree_rootRRRLLRRRL tree_rootRRRLLRRRR

private lemma ok_rootRRRLLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 true) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLLRRR = true := by
  unfold tree_rootRRRLLRRR; exact checkTree_split_ok ok_rootRRRLLRRRL ok_rootRRRLLRRRR

private def tree_rootRRRLLRR : SWARTree := .split 9 tree_rootRRRLLRRL tree_rootRRRLLRRR

private lemma ok_rootRRRLLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLLRR = true := by
  unfold tree_rootRRRLLRR; exact checkTree_split_ok ok_rootRRRLLRRL ok_rootRRRLLRRR

private def tree_rootRRRLLR : SWARTree := .split 4 tree_rootRRRLLRL tree_rootRRRLLRR

private lemma ok_rootRRRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))) tree_rootRRRLLR = true := by
  unfold tree_rootRRRLLR; exact checkTree_split_ok ok_rootRRRLLRL ok_rootRRRLLRR

private def tree_rootRRRLL : SWARTree := .split 6 tree_rootRRRLLL tree_rootRRRLLR

private lemma ok_rootRRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))) tree_rootRRRLL = true := by
  unfold tree_rootRRRLL; exact checkTree_split_ok ok_rootRRRLLL ok_rootRRRLLR

private def tree_rootRRRLRL : SWARTree :=
  (.pruneOrd 3 7)

private lemma ok_rootRRRLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))) tree_rootRRRLRL = true := by
  unfold tree_rootRRRLRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRRRLRRL : SWARTree :=
  (.pruneOrd 3 9)

private lemma ok_rootRRRLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 true) 9 false) (splitHalf (getAx 9) false (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLRRL = true := by
  unfold tree_rootRRRLRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRRRLRRRL : SWARTree :=
  (.split 6
    (.split 8
      (.split 4
        (.split 6
          (.split 8
            (.leaf 0)
            (.pruneOrd 8 4))
          (.pruneOrd 6 4))
        (.split 5
          (.split 6
            (.leaf 256)
            (.split 8
              (.leaf 0)
              (.split 4
                (.split 6
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 4))
                  (.pruneOrd 6 4))
                (.split 6
                  (.leaf 256)
                  (.leaf 256)))))
          (.split 6
            (.split 8
              (.leaf 0)
              (.split 4
                (.split 8
                  (.leaf 0)
                  (.pruneOrd 8 4))
                (.split 5
                  (.leaf 256)
                  (.leaf 256))))
            (.split 8
              (.split 4
                (.split 6
                  (.leaf 0)
                  (.pruneOrd 6 4))
                (.split 5
                  (.leaf 64)
                  (.leaf 64)))
              (.split 4
                (.split 6
                  (.split 8
                    (.leaf 0)
                    (.pruneOrd 8 4))
                  (.pruneOrd 6 4))
                (.split 5
                  (.split 6
                    (.split 8
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0))
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0)))
                    (.split 8
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0))
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0))))
                  (.split 6
                    (.split 8
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0))
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0)))
                    (.split 8
                      (.split 0
                        (.split 3
                          (.leaf 0)
                          (.pruneOrd 3 0))
                        (.leaf 0))
                      (.leaf 0)))))))))
      (.pruneOrd 8 4))
    (.pruneOrd 6 4))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 true) 9 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 9) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLRRRL = true := rfl

private def tree_rootRRRLRRRR : SWARTree :=
  (.split 6
    (.split 8
      (.split 5
        (.split 6
          (.leaf 256)
          (.split 8
            (.leaf 0)
            (.split 6
              (.leaf 256)
              (.leaf 256))))
        (.split 6
          (.split 8
            (.leaf 0)
            (.split 5
              (.leaf 256)
              (.leaf 256)))
          (.split 8
            (.split 5
              (.leaf 64)
              (.leaf 64))
            (.split 5
              (.split 6
                (.split 8
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0))
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0)))
                (.split 8
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0))
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0))))
              (.split 6
                (.split 8
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0))
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0)))
                (.split 8
                  (.split 0
                    (.split 3
                      (.leaf 0)
                      (.pruneOrd 3 0))
                    (.leaf 0))
                  (.leaf 0)))))))
      (.split 5
        (.leaf 64)
        (.split 6
          (.leaf 0)
          (.leaf 32))))
    (.split 8
      (.split 5
        (.leaf 256)
        (.split 8
          (.leaf 0)
          (.leaf 32)))
      (.leaf 32)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 true) 9 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 9) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))))) tree_rootRRRLRRRR = true := rfl

private def tree_rootRRRLRRR : SWARTree := .split 4 tree_rootRRRLRRRL tree_rootRRRLRRRR

private lemma ok_rootRRRLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 true) 9 true) (splitHalf (getAx 9) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))))) tree_rootRRRLRRR = true := by
  unfold tree_rootRRRLRRR; exact checkTree_split_ok ok_rootRRRLRRRL ok_rootRRRLRRRR

private def tree_rootRRRLRR : SWARTree := .split 9 tree_rootRRRLRRL tree_rootRRRLRRR

private lemma ok_rootRRRLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))))) tree_rootRRRLRR = true := by
  unfold tree_rootRRRLRR; exact checkTree_split_ok ok_rootRRRLRRL ok_rootRRRLRRR

private def tree_rootRRRLR : SWARTree := .split 7 tree_rootRRRLRL tree_rootRRRLRR

private lemma ok_rootRRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))))) tree_rootRRRLR = true := by
  unfold tree_rootRRRLR; exact checkTree_split_ok ok_rootRRRLRL ok_rootRRRLRR

private def tree_rootRRRL : SWARTree := .split 3 tree_rootRRRLL tree_rootRRRLR

private lemma ok_rootRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))) tree_rootRRRL = true := by
  unfold tree_rootRRRL; exact checkTree_split_ok ok_rootRRRLL ok_rootRRRLR

private def tree_rootRRRR : SWARTree :=
  (.split 4
    (.split 6
      (.split 8
        (.split 7
          (.split 3
            (.leaf 0)
            (.pruneOrd 3 7))
          (.split 4
            (.split 6
              (.split 8
                (.leaf 0)
                (.pruneOrd 8 4))
              (.pruneOrd 6 4))
            (.split 6
              (.leaf 256)
              (.split 8
                (.leaf 0)
                (.leaf 72)))))
        (.pruneOrd 8 4))
      (.pruneOrd 6 4))
    (.split 3
      (.split 7
        (.split 8
          (.split 3
            (.leaf 256)
            (.split 7
              (.pruneOrd 3 7)
              (.split 8
                (.leaf 0)
                (.leaf 72))))
          (.pruneOrd 8 7))
        (.split 6
          (.split 9
            (.split 8
              (.leaf 0)
              (.pruneOrd 8 9))
            (.split 3
              (.leaf 67)
              (.split 6
                (.leaf 1)
                (.leaf 415))))
          (.split 9
            (.pruneOrd 6 9)
            (.split 8
              (.split 3
                (.leaf 256)
                (.split 8
                  (.leaf 0)
                  (.leaf 8)))
              (.leaf 72)))))
      (.split 7
        (.pruneOrd 3 7)
        (.split 9
          (.pruneOrd 3 9)
          (.split 6
            (.split 8
              (.split 6
                (.leaf 256)
                (.split 8
                  (.leaf 0)
                  (.leaf 64)))
              (.leaf 72))
            (.split 8
              (.leaf 264)
              (.leaf 0)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))))) tree_rootRRRR = true := rfl

private def tree_rootRRR : SWARTree := .split 5 tree_rootRRRL tree_rootRRRR

private lemma ok_rootRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 2 true) 1 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP)))) tree_rootRRR = true := by
  unfold tree_rootRRR; exact checkTree_split_ok ok_rootRRRL ok_rootRRRR

private def tree_rootRR : SWARTree := .split 0 tree_rootRRL tree_rootRRR

private lemma ok_rootRR : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 2 true) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 2) true (rootP))) tree_rootRR = true := by
  unfold tree_rootRR; exact checkTree_split_ok ok_rootRRL ok_rootRRR

private def tree_rootR : SWARTree := .split 1 tree_rootRL tree_rootRR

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
  have hd_3_0 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[0]'(by decide)) (List.getElem_mem _)
  have hd_3_1 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[1]'(by decide)) (List.getElem_mem _)
  have hd_3_7 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[2]'(by decide)) (List.getElem_mem _)
  have hd_3_10 : (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[3]'(by decide)) (List.getElem_mem _)
  have hd_6_0 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[4]'(by decide)) (List.getElem_mem _)
  have hd_6_1 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[5]'(by decide)) (List.getElem_mem _)
  have hd_6_4 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[6]'(by decide)) (List.getElem_mem _)
  have hd_6_10 : (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[7]'(by decide)) (List.getElem_mem _)
  have hd_9_0 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 0 : ℝ) :=
    hdir (directOrdSteps[8]'(by decide)) (List.getElem_mem _)
  have hd_9_1 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 1 : ℝ) :=
    hdir (directOrdSteps[9]'(by decide)) (List.getElem_mem _)
  have hd_9_4 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ) :=
    hdir (directOrdSteps[10]'(by decide)) (List.getElem_mem _)
  have hd_9_7 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 7 : ℝ) :=
    hdir (directOrdSteps[11]'(by decide)) (List.getElem_mem _)
  have hd_9_10 : (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 10 : ℝ) :=
    hdir (directOrdSteps[12]'(by decide)) (List.getElem_mem _)
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_3_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_3_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_3_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 3 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_3_10
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_6_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_6_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_6_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 6 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_6_10
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 0 : ℝ)
    exact hd_9_0
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_9_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 4 : ℝ)
    exact hd_9_4
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 7 : ℝ)
    exact hd_9_7
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 9 : ℝ) ≤ (qEff flip S.F 10 : ℝ)
    exact hd_9_10

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR02
