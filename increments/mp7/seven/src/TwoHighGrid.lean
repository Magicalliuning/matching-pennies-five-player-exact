import TwoHighMean
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

open Cubes Cubes.Law

inductive Choice where
  | plain | taxed | slope

def cpD (s x y : Law) := x+y-x*y-x*y*s
def cpU (s x y : Law) := x*y*Channel.pre x y s
def cpX (s x y : Law) := x*y*cpU s x y
def cpA (s x y : Law) := 2*(1-x)*cpX s x y
def cpB (s x y : Law) := x*Channel.post x y s
def cpV (x : Law) := x*(1-x*x)
def cpT (s x y : Law) := 8*cpX s x y*Channel.post x y s
def cpG (s x y z : Law) := (3*cpD s x y+5*cpU s x y-8*cpD s x y*z)*(3-(x+y)*s-z)
def rawBound (s x y : Law) := 619*cpD s x y-1000*cpT s x y
def weighted (s x y z : Law) := 619*cpG s x y z-9000*cpT s x y*(1-z)^2
def slopeA (s x y z : Law) :=
  (cpV x-cpB s x y)*cpG s x y z - cpA s x y*9*(1-z)^2
def slopeB (s x y z : Law) :=
  (cpV x*cpD s x y-cpA s x y)*cpG s x y z -
    cpD s x y*cpB s x y*cpD s x y*9*(1-z)^2

def edges (B : Region) (P : Law → Law → Law → Law → Law) :=
  Law.test 300 B (Porch.L (fun s x y => P s x y 0)) &&
  Law.test 300 B (Porch.L (fun s x y => P s x y (x*s)))

def testAt (B : Region) : Choice → Bool
  | .plain => Law.test 300 B (Porch.L rawBound)
  | .taxed => edges B weighted
  | .slope => edges B slopeA && edges B slopeB

def tree : Channel.Grid Choice :=
  (.split .mass
    (.leaf .plain)
    (.split .prob
      (.split .arm
        (.leaf .taxed)
        (.split .mass
          (.leaf .taxed)
          (.split .arm
            (.leaf .taxed)
            (.leaf .taxed))))
      (.split .arm
        (.split .prob
          (.leaf .taxed)
          (.split .arm
            (.leaf .plain)
            (.split .mass
              (.leaf .plain)
              (.split .prob
                (.split .prob
                  (.leaf .taxed)
                  (.leaf .plain))
                (.leaf .plain)))))
        (.split .prob
          (.leaf .taxed)
          (.split .arm
            (.split .mass
              (.leaf .taxed)
              (.split .prob
                (.split .arm
                  (.split .mass
                    (.leaf .taxed)
                    (.split .prob
                      (.leaf .taxed)
                      (.split .arm
                        (.split .mass
                          (.leaf .taxed)
                          (.split .prob
                            (.split .prob
                              (.leaf .taxed)
                              (.leaf .plain))
                            (.leaf .plain)))
                        (.leaf .taxed))))
                  (.leaf .taxed))
                (.split .arm
                  (.split .mass
                    (.split .prob
                      (.leaf .taxed)
                      (.leaf .plain))
                    (.leaf .plain))
                  (.split .prob
                    (.leaf .taxed)
                    (.split .prob
                      (.leaf .taxed)
                      (.leaf .plain))))))
            (.split .mass
              (.leaf .slope)
              (.leaf .taxed)))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem cert : runGrid testAt Porch.unit tree=true := by decide +kernel


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
