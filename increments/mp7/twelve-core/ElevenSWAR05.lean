import ElevenMask

/-! Analytic SWAR certificate #5 (`G10`, `code = 4`):
    302 leaves, 625 sosAxis calls, pure kernel `rfl`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR05
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx)
open ElevenSWAR (SWARTree checkSWAR checkTree rootBox boxHalf splitHalf getAx mulMask TipCond)
open ElevenMask

set_option exponentiation.threshold 1100

def gIdx : Fin 22 := 10
def codeVal : ℕ := 4
def mVec : Fin 7 → ℕ := ![1, 232, 232, 232, 232, 232, 232]
def siVal : Fin 11 := 4
def sjVal : Fin 11 := 7
lemma si_lt_sj : siVal < sjVal := by decide

def ordsList : List (Idx × Idx) := [(0, 1), (2, 5), (7, 8)]

def tipsList : List (Idx × Idx × Bool) := [(0, 1, true)]

def directOrdSteps : List OrdStep := [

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
  (.split 0
    (.split 0
      (.pruneTip 0 1 true)
      (.split 0
        (.pruneTip 0 1 true)
        (.split 1
          (.pruneTip 0 1 true)
          (.split 1
            (.pruneTip 0 1 true)
            (.split 4
              (.split 7
                (.split 2
                  (.leaf 492)
                  (.split 5
                    (.pruneOrd 2 5)
                    (.leaf 300)))
                (.split 8
                  (.pruneOrd 7 8)
                  (.split 3
                    (.split 2
                      (.leaf 96)
                      (.split 5
                        (.pruneOrd 2 5)
                        (.leaf 4)))
                    (.split 5
                      (.split 2
                        (.leaf 0)
                        (.pruneOrd 2 5))
                      (.leaf 8)))))
              (.split 7
                (.split 2
                  (.split 3
                    (.leaf 124)
                    (.split 5
                      (.leaf 0)
                      (.leaf 500)))
                  (.split 5
                    (.pruneOrd 2 5)
                    (.leaf 380)))
                (.split 8
                  (.pruneOrd 7 8)
                  (.split 3
                    (.split 2
                      (.split 5
                        (.split 6
                          (.leaf 0)
                          (.leaf 16))
                        (.leaf 16))
                      (.split 5
                        (.pruneOrd 2 5)
                        (.leaf 84)))
                    (.split 5
                      (.split 2
                        (.leaf 8)
                        (.pruneOrd 2 5))
                      (.split 3
                        (.split 4
                          (.leaf 48)
                          (.leaf 0))
                        (.leaf 48)))))))))))
    (.pruneOrd 0 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootL : checkTree ordsList tipsList (boxHalf (rootBox) 1 false) (splitHalf (getAx 1) false (rootP)) tree_rootL = true := rfl

private def tree_rootRLL : SWARTree :=
  (.pruneTip 0 1 true)

set_option maxRecDepth 100000 in
private lemma ok_rootRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP)))) tree_rootRLL = true := by
  unfold tree_rootRLL; exact checkTree_pruneTip_irrel _ rfl

private def tree_rootRLRL : SWARTree :=
  (.split 7
    (.split 5
      (.split 2
        (.leaf 366)
        (.pruneOrd 2 5))
      (.split 2
        (.split 8
          (.split 6
            (.leaf 196)
            (.leaf 0))
          (.split 3
            (.split 6
              (.leaf 12)
              (.leaf 0))
            (.split 2
              (.leaf 392)
              (.leaf 396))))
        (.split 6
          (.split 3
            (.split 2
              (.leaf 104)
              (.split 5
                (.pruneOrd 2 5)
                (.leaf 0)))
            (.split 8
              (.leaf 0)
              (.leaf 12)))
          (.split 8
            (.leaf 0)
            (.leaf 100)))))
    (.split 8
      (.pruneOrd 7 8)
      (.split 3
        (.split 2
          (.split 5
            (.split 6
              (.leaf 0)
              (.leaf 320))
            (.leaf 224))
          (.split 5
            (.pruneOrd 2 5)
            (.leaf 70)))
        (.split 5
          (.split 2
            (.leaf 364)
            (.pruneOrd 2 5))
          (.split 1
            (.split 3
              (.split 5
                (.leaf 172)
                (.leaf 136))
              (.leaf 160))
            (.split 3
              (.split 5
                (.split 7
                  (.leaf 4)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 4)))
                (.leaf 140))
              (.split 5
                (.leaf 420)
                (.leaf 128))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 0) true (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP))))) tree_rootRLRL = true := rfl

private def tree_rootRLRRL : SWARTree :=
  (.split 5
    (.split 2
      (.leaf 382)
      (.pruneOrd 2 5))
    (.split 2
      (.split 8
        (.split 6
          (.leaf 206)
          (.leaf 0))
        (.split 3
          (.split 6
            (.leaf 14)
            (.leaf 0))
          (.split 2
            (.split 1
              (.leaf 56)
              (.leaf 430))
            (.leaf 398))))
      (.split 6
        (.split 3
          (.split 2
            (.leaf 104)
            (.split 5
              (.pruneOrd 2 5)
              (.leaf 0)))
          (.split 8
            (.leaf 0)
            (.leaf 12)))
        (.split 8
          (.leaf 0)
          (.leaf 100)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 true) 4 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP)))))) tree_rootRLRRL = true := rfl

private def tree_rootRLRRR : SWARTree :=
  (.split 8
    (.pruneOrd 7 8)
    (.split 3
      (.split 2
        (.split 5
          (.split 6
            (.leaf 18)
            (.split 1
              (.split 4
                (.leaf 338)
                (.leaf 66))
              (.split 4
                (.leaf 336)
                (.leaf 0))))
          (.split 1
            (.split 4
              (.leaf 242)
              (.leaf 98))
            (.split 4
              (.leaf 240)
              (.leaf 0))))
        (.split 5
          (.pruneOrd 2 5)
          (.leaf 86)))
      (.split 5
        (.split 2
          (.split 1
            (.split 3
              (.split 4
                (.leaf 8)
                (.leaf 0))
              (.leaf 16))
            (.split 3
              (.split 4
                (.leaf 62)
                (.leaf 0))
              (.leaf 20)))
          (.pruneOrd 2 5))
        (.split 1
          (.split 3
            (.split 4
              (.split 5
                (.split 7
                  (.leaf 28)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))
                (.leaf 152))
              (.split 5
                (.leaf 10)
                (.leaf 0)))
            (.split 4
              (.split 5
                (.leaf 400)
                (.leaf 144))
              (.leaf 32)))
          (.split 3
            (.split 4
              (.split 5
                (.split 7
                  (.leaf 310)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 6)))
                (.split 7
                  (.leaf 6)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0))))
              (.leaf 40))
            (.split 4
              (.split 5
                (.split 7
                  (.leaf 18)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))
                (.leaf 400))
              (.leaf 32)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRLRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 true) 4 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP)))))) tree_rootRLRRR = true := rfl

private def tree_rootRLRR : SWARTree := .split 7 tree_rootRLRRL tree_rootRLRRR

private lemma ok_rootRLRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP))))) tree_rootRLRR = true := by
  unfold tree_rootRLRR; exact checkTree_split_ok ok_rootRLRRL ok_rootRLRRR

private def tree_rootRLR : SWARTree := .split 4 tree_rootRLRL tree_rootRLRR

private lemma ok_rootRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 false) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP)))) tree_rootRLR = true := by
  unfold tree_rootRLR; exact checkTree_split_ok ok_rootRLRL ok_rootRLRR

private def tree_rootRL : SWARTree := .split 0 tree_rootRLL tree_rootRLR

private lemma ok_rootRL : checkTree ordsList tipsList (boxHalf (boxHalf (rootBox) 1 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 1) true (rootP))) tree_rootRL = true := by
  unfold tree_rootRL; exact checkTree_split_ok ok_rootRLL ok_rootRLR

private def tree_rootRRLL : SWARTree :=
  (.split 5
    (.split 2
      (.split 8
        (.leaf 79)
        (.split 3
          (.split 6
            (.leaf 0)
            (.leaf 1))
          (.leaf 1)))
      (.pruneOrd 2 5))
    (.split 2
      (.split 8
        (.split 6
          (.split 0
            (.split 1
              (.leaf 455)
              (.split 2
                (.leaf 449)
                (.leaf 65)))
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 196)))
          (.leaf 1))
        (.split 3
          (.split 6
            (.leaf 15)
            (.leaf 0))
          (.split 0
            (.split 2
              (.split 1
                (.split 3
                  (.leaf 43)
                  (.leaf 3))
                (.split 3
                  (.leaf 161)
                  (.leaf 129)))
              (.split 1
                (.leaf 9)
                (.split 3
                  (.leaf 129)
                  (.leaf 129))))
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 12)))))
      (.split 6
        (.split 3
          (.split 2
            (.leaf 107)
            (.split 5
              (.pruneOrd 2 5)
              (.leaf 0)))
          (.split 8
            (.leaf 1)
            (.split 0
              (.leaf 13)
              (.split 1
                (.pruneOrd 0 1)
                (.leaf 0)))))
        (.split 8
          (.leaf 1)
          (.split 0
            (.leaf 101)
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 0)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 false) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 4) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))) tree_rootRRLL = true := rfl

private def tree_rootRRLR : SWARTree :=
  (.split 8
    (.pruneOrd 7 8)
    (.split 3
      (.split 2
        (.split 5
          (.split 6
            (.split 0
              (.leaf 2)
              (.split 1
                (.pruneOrd 0 1)
                (.leaf 0)))
            (.split 0
              (.split 1
                (.split 6
                  (.leaf 387)
                  (.leaf 131))
                (.leaf 321))
              (.split 1
                (.pruneOrd 0 1)
                (.leaf 64))))
          (.split 0
            (.split 1
              (.split 5
                (.leaf 195)
                (.leaf 131))
              (.leaf 225))
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 32))))
        (.split 5
          (.pruneOrd 2 5)
          (.leaf 71)))
      (.split 5
        (.split 2
          (.split 0
            (.split 1
              (.split 3
                (.leaf 387)
                (.leaf 131))
              (.leaf 365))
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 8)))
          (.pruneOrd 2 5))
        (.split 0
          (.split 1
            (.split 3
              (.split 5
                (.split 7
                  (.leaf 423)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))
                (.split 7
                  (.leaf 387)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0))))
              (.split 5
                (.split 7
                  (.leaf 419)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))
                (.split 7
                  (.leaf 387)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))))
            (.split 3
              (.split 5
                (.split 7
                  (.leaf 295)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 4)))
                (.split 7
                  (.leaf 389)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0))))
              (.split 5
                (.split 7
                  (.leaf 289)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0)))
                (.split 7
                  (.leaf 385)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0))))))
          (.split 1
            (.pruneOrd 0 1)
            (.split 3
              (.split 5
                (.leaf 168)
                (.leaf 136))
              (.split 5
                (.leaf 160)
                (.leaf 128))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 false) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 4) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))) tree_rootRRLR = true := rfl

private def tree_rootRRL : SWARTree := .split 7 tree_rootRRLL tree_rootRRLR

private lemma ok_rootRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 false) (splitHalf (getAx 4) false (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))) tree_rootRRL = true := by
  unfold tree_rootRRL; exact checkTree_split_ok ok_rootRRLL ok_rootRRLR

private def tree_rootRRRLLL : SWARTree :=
  (.split 5
    (.split 8
      (.split 7
        (.leaf 0)
        (.pruneOrd 7 8))
      (.split 7
        (.leaf 1)
        (.split 0
          (.split 1
            (.split 4
              (.split 7
                (.leaf 0)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 0)))
              (.split 7
                (.leaf 0)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 0))))
            (.split 4
              (.leaf 1)
              (.leaf 0)))
          (.split 1
            (.pruneOrd 0 1)
            (.leaf 16)))))
    (.split 7
      (.split 8
        (.leaf 0)
        (.split 0
          (.split 1
            (.leaf 49)
            (.leaf 29))
          (.split 1
            (.pruneOrd 0 1)
            (.leaf 16))))
      (.split 8
        (.pruneOrd 7 8)
        (.split 0
          (.split 1
            (.split 4
              (.split 5
                (.split 7
                  (.leaf 307)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 1)))
                (.split 7
                  (.leaf 2)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 0))))
              (.split 5
                (.split 7
                  (.leaf 2)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 1)))
                (.leaf 2)))
            (.split 4
              (.split 5
                (.split 7
                  (.leaf 1)
                  (.split 8
                    (.pruneOrd 7 8)
                    (.leaf 1)))
                (.leaf 145))
              (.leaf 161)))
          (.split 1
            (.pruneOrd 0 1)
            (.split 4
              (.split 5
                (.leaf 144)
                (.leaf 16))
              (.leaf 32)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 false) 2 false) 6 false) (splitHalf (getAx 6) false (splitHalf (getAx 2) false (splitHalf (getAx 3) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))) tree_rootRRRLLL = true := rfl

private def tree_rootRRRLLR : SWARTree :=
  (.split 8
    (.split 7
      (.leaf 3)
      (.pruneOrd 7 8))
    (.split 7
      (.split 0
        (.split 1
          (.leaf 51)
          (.leaf 49))
        (.split 1
          (.pruneOrd 0 1)
          (.leaf 0)))
      (.split 0
        (.split 1
          (.split 4
            (.split 6
              (.split 7
                (.leaf 339)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 49)))
              (.split 7
                (.leaf 18)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 0))))
            (.split 6
              (.split 7
                (.leaf 66)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 1)))
              (.leaf 2)))
          (.split 4
            (.split 6
              (.split 7
                (.leaf 17)
                (.split 8
                  (.pruneOrd 7 8)
                  (.leaf 49)))
              (.leaf 305))
            (.leaf 353)))
        (.split 1
          (.pruneOrd 0 1)
          (.split 4
            (.split 6
              (.leaf 432)
              (.leaf 16))
            (.leaf 96))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 false) 2 false) 6 true) (splitHalf (getAx 6) true (splitHalf (getAx 2) false (splitHalf (getAx 3) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))) tree_rootRRRLLR = true := rfl

private def tree_rootRRRLL : SWARTree := .split 6 tree_rootRRRLLL tree_rootRRRLLR

private lemma ok_rootRRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 false) 2 false) (splitHalf (getAx 2) false (splitHalf (getAx 3) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))) tree_rootRRRLL = true := by
  unfold tree_rootRRRLL; exact checkTree_split_ok ok_rootRRRLLL ok_rootRRRLLR

private def tree_rootRRRLR : SWARTree :=
  (.split 5
    (.pruneOrd 2 5)
    (.split 6
      (.split 2
        (.split 7
          (.leaf 367)
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 1)))
        (.split 5
          (.pruneOrd 2 5)
          (.leaf 1)))
      (.split 7
        (.split 8
          (.leaf 1)
          (.split 0
            (.leaf 359)
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 0))))
        (.split 8
          (.pruneOrd 7 8)
          (.leaf 1)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 false) 2 true) (splitHalf (getAx 2) true (splitHalf (getAx 3) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))) tree_rootRRRLR = true := rfl

private def tree_rootRRRL : SWARTree := .split 2 tree_rootRRRLL tree_rootRRRLR

private lemma ok_rootRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 false) (splitHalf (getAx 3) false (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))) tree_rootRRRL = true := by
  unfold tree_rootRRRL; exact checkTree_split_ok ok_rootRRRLL ok_rootRRRLR

private def tree_rootRRRRL : SWARTree :=
  (.split 2
    (.split 5
      (.split 8
        (.leaf 71)
        (.split 0
          (.split 1
            (.leaf 10)
            (.leaf 0))
          (.split 1
            (.pruneOrd 0 1)
            (.leaf 0))))
      (.split 8
        (.split 6
          (.split 0
            (.split 1
              (.leaf 463)
              (.split 2
                (.leaf 449)
                (.leaf 65)))
            (.split 1
              (.pruneOrd 0 1)
              (.leaf 196)))
          (.leaf 1))
        (.split 0
          (.split 1
            (.split 3
              (.split 4
                (.split 5
                  (.leaf 2)
                  (.leaf 287))
                (.leaf 10))
              (.split 4
                (.leaf 311)
                (.leaf 0)))
            (.split 2
              (.split 3
                (.split 4
                  (.leaf 433)
                  (.leaf 0))
                (.leaf 433))
              (.split 3
                (.leaf 129)
                (.leaf 129))))
          (.split 1
            (.pruneOrd 0 1)
            (.split 3
              (.leaf 48)
              (.leaf 52))))))
    (.split 5
      (.pruneOrd 2 5)
      (.split 8
        (.leaf 1)
        (.split 0
          (.leaf 303)
          (.split 1
            (.pruneOrd 0 1)
            (.leaf 0))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 false) (splitHalf (getAx 7) false (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))) tree_rootRRRRL = true := rfl

private def tree_rootRRRRRL : SWARTree :=
  (.pruneOrd 7 8)

set_option maxRecDepth 100000 in
private lemma ok_rootRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 false) (splitHalf (getAx 8) false (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))) tree_rootRRRRRL = true := by
  unfold tree_rootRRRRRL; exact checkTree_pruneOrd_irrel _ rfl

private def tree_rootRRRRRRL : SWARTree :=
  (.split 2
    (.split 0
      (.split 1
        (.split 3
          (.split 4
            (.split 7
              (.leaf 283)
              (.split 8
                (.pruneOrd 7 8)
                (.leaf 1)))
            (.split 7
              (.leaf 10)
              (.split 8
                (.pruneOrd 7 8)
                (.leaf 1))))
          (.split 4
            (.split 7
              (.leaf 18)
              (.split 8
                (.pruneOrd 7 8)
                (.leaf 0)))
            (.leaf 2)))
        (.split 3
          (.split 4
            (.split 7
              (.leaf 25)
              (.split 8
                (.pruneOrd 7 8)
                (.leaf 1)))
            (.leaf 9))
          (.split 4
            (.leaf 277)
            (.leaf 0))))
      (.split 1
        (.pruneOrd 0 1)
        (.split 3
          (.split 4
            (.leaf 408)
            (.leaf 0))
          (.leaf 272))))
    (.pruneOrd 2 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 false) (splitHalf (getAx 5) false (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))))) tree_rootRRRRRRL = true := rfl

private def tree_rootRRRRRRRLL : SWARTree :=
  (.split 3
    (.split 4
      (.split 5
        (.split 7
          (.split 8
            (.leaf 63)
            (.split 2
              (.split 6
                (.split 9
                  (.split 1
                    (.split 0
                      (.leaf 0)
                      (.pruneOrd 0 1))
                    (.split 0
                      (.leaf 10)
                      (.leaf 27)))
                  (.leaf 0))
                (.leaf 0))
              (.split 2
                (.leaf 0)
                (.pruneOrd 2 5))))
          (.split 8
            (.pruneOrd 7 8)
            (.split 2
              (.split 6
                (.split 9
                  (.split 0
                    (.leaf 58)
                    (.split 1
                      (.pruneOrd 0 1)
                      (.leaf 11)))
                  (.leaf 0))
                (.leaf 0))
              (.split 2
                (.leaf 0)
                (.pruneOrd 2 5)))))
        (.split 7
          (.split 8
            (.leaf 10)
            (.leaf 155))
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0))))
      (.split 5
        (.split 7
          (.split 8
            (.leaf 2)
            (.leaf 2))
          (.split 8
            (.pruneOrd 7 8)
            (.split 2
              (.split 6
                (.split 9
                  (.split 0
                    (.leaf 2)
                    (.split 1
                      (.pruneOrd 0 1)
                      (.leaf 0)))
                  (.leaf 0))
                (.leaf 0))
              (.split 2
                (.leaf 0)
                (.pruneOrd 2 5)))))
        (.leaf 395)))
    (.split 4
      (.split 5
        (.split 7
          (.split 8
            (.leaf 18)
            (.leaf 0))
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0)))
        (.split 7
          (.leaf 403)
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0))))
      (.split 5
        (.leaf 419)
        (.leaf 2))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRRRRRLL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 true) 0 false) 1 false) (splitHalf (getAx 1) false (splitHalf (getAx 0) false (splitHalf (getAx 5) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))))))) tree_rootRRRRRRRLL = true := rfl

private def tree_rootRRRRRRRLR : SWARTree :=
  (.split 3
    (.split 4
      (.split 5
        (.split 7
          (.split 8
            (.leaf 7)
            (.leaf 31))
          (.split 8
            (.pruneOrd 7 8)
            (.split 2
              (.split 6
                (.split 9
                  (.split 0
                    (.leaf 11)
                    (.leaf 8))
                  (.leaf 0))
                (.leaf 0))
              (.split 2
                (.leaf 0)
                (.pruneOrd 2 5)))))
        (.split 7
          (.split 8
            (.leaf 1)
            (.leaf 1))
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0))))
      (.split 5
        (.split 7
          (.leaf 1)
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0)))
        (.leaf 9)))
    (.split 4
      (.split 5
        (.split 7
          (.leaf 307)
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0)))
        (.split 7
          (.leaf 403)
          (.split 8
            (.pruneOrd 7 8)
            (.leaf 0))))
      (.leaf 161)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRRRRRLR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 true) 0 false) 1 true) (splitHalf (getAx 1) true (splitHalf (getAx 0) false (splitHalf (getAx 5) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))))))) tree_rootRRRRRRRLR = true := rfl

private def tree_rootRRRRRRRL : SWARTree := .split 1 tree_rootRRRRRRRLL tree_rootRRRRRRRLR

private lemma ok_rootRRRRRRRL : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 true) 0 false) (splitHalf (getAx 0) false (splitHalf (getAx 5) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))))) tree_rootRRRRRRRL = true := by
  unfold tree_rootRRRRRRRL; exact checkTree_split_ok ok_rootRRRRRRRLL ok_rootRRRRRRRLR

private def tree_rootRRRRRRRR : SWARTree :=
  (.split 1
    (.pruneOrd 0 1)
    (.split 3
      (.split 4
        (.split 5
          (.split 7
            (.leaf 312)
            (.split 8
              (.pruneOrd 7 8)
              (.leaf 0)))
          (.split 7
            (.leaf 400)
            (.split 8
              (.pruneOrd 7 8)
              (.leaf 0))))
        (.split 5
          (.leaf 168)
          (.leaf 0)))
      (.split 4
        (.split 5
          (.split 7
            (.leaf 48)
            (.split 8
              (.pruneOrd 7 8)
              (.leaf 0)))
          (.leaf 400))
        (.leaf 32))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private lemma ok_rootRRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 true) 0 true) (splitHalf (getAx 0) true (splitHalf (getAx 5) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))))) tree_rootRRRRRRRR = true := rfl

private def tree_rootRRRRRRR : SWARTree := .split 0 tree_rootRRRRRRRL tree_rootRRRRRRRR

private lemma ok_rootRRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) 5 true) (splitHalf (getAx 5) true (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))))) tree_rootRRRRRRR = true := by
  unfold tree_rootRRRRRRR; exact checkTree_split_ok ok_rootRRRRRRRL ok_rootRRRRRRRR

private def tree_rootRRRRRR : SWARTree := .split 5 tree_rootRRRRRRL tree_rootRRRRRRR

private lemma ok_rootRRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) 8 true) (splitHalf (getAx 8) true (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))))) tree_rootRRRRRR = true := by
  unfold tree_rootRRRRRR; exact checkTree_split_ok ok_rootRRRRRRL ok_rootRRRRRRR

private def tree_rootRRRRR : SWARTree := .split 8 tree_rootRRRRRL tree_rootRRRRRR

private lemma ok_rootRRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) 7 true) (splitHalf (getAx 7) true (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))))) tree_rootRRRRR = true := by
  unfold tree_rootRRRRR; exact checkTree_split_ok ok_rootRRRRRL ok_rootRRRRRR

private def tree_rootRRRR : SWARTree := .split 7 tree_rootRRRRL tree_rootRRRRR

private lemma ok_rootRRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) 3 true) (splitHalf (getAx 3) true (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP))))) tree_rootRRRR = true := by
  unfold tree_rootRRRR; exact checkTree_split_ok ok_rootRRRRL ok_rootRRRRR

private def tree_rootRRR : SWARTree := .split 3 tree_rootRRRL tree_rootRRRR

private lemma ok_rootRRR : checkTree ordsList tipsList (boxHalf (boxHalf (boxHalf (rootBox) 1 true) 0 true) 4 true) (splitHalf (getAx 4) true (splitHalf (getAx 0) true (splitHalf (getAx 1) true (rootP)))) tree_rootRRR = true := by
  unfold tree_rootRRR; exact checkTree_split_ok ok_rootRRRL ok_rootRRRR

private def tree_rootRR : SWARTree := .split 4 tree_rootRRL tree_rootRRR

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
    (haut01 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 1 : ℝ))
    (haut89 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ))
    (haut25 : (qEff flip S.F 2 : ℝ) ≤ (qEff flip S.F 5 : ℝ))
    (htips : ∀ tp ∈ tipsList, drop11 sjVal tp.1 ≠ siVal ∧ drop11 sjVal tp.2.1 ≠ siVal ∧
      TipCond (fun k => (qEff flip S.F (drop11 sjVal k) : ℝ)) tp.1 tp.2.1 tp.2.2) : False := by
  have hd_0_1 : (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 1 : ℝ) := haut01
  have hd_8_9 : (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ) := haut89
  have hd_2_5 : (qEff flip S.F 2 : ℝ) ≤ (qEff flip S.F 5 : ℝ) := haut25
  refine S.swar_false si_lt_sj swar_ok ?_ htips
  intro pr hpr
  simp only [ordsList, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 0 : ℝ) ≤ (qEff flip S.F 1 : ℝ)
    exact hd_0_1
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 2 : ℝ) ≤ (qEff flip S.F 5 : ℝ)
    exact hd_2_5
  · refine ⟨by decide, by decide, ?_⟩
    change (qEff flip S.F 8 : ℝ) ≤ (qEff flip S.F 9 : ℝ)
    exact hd_8_9

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR05
