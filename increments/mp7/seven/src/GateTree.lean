import GatePrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section


open Cubes Cubes.Law

inductive Grid (α : Type) where
  | leaf : α → Grid α
  | split : Petal.Coord → Grid α → Grid α → Grid α

def runGrid {α : Type} (testAt : Region → α → Bool) (B : Region) : Grid α → Bool
  | .leaf a => testAt B a
  | .split d l r => runGrid testAt (Porch.shift B d false) l &&
      runGrid testAt (Porch.shift B d true) r

lemma cover {α : Type} {testAt : Region → α → Bool} {B : Region} {P : Point} {G : Grid α}
    (ha : Law.on B P) (hc : runGrid testAt B G = true) :
    ∃ (C : Region) (a : α), Law.on C P ∧ testAt C a=true := by
  induction G generalizing B with
  | leaf a => exact ⟨B,a,ha,hc⟩
  | split d l r hl hr =>
    rw [runGrid,Bool.and_eq_true] at hc
    exact (Porch.split _ ha d).elim (fun u => hl u hc.1) (fun u => hr u hc.2)

def pre (x y s : Law) := 1-(x+y-1)*s
def post (x y s : Law) := 1-x*y-(2-x-y)*(x*y*s)
def pol (x y s : Law) (b : Bool) :=
  (619:Law)*(pre x y s+3*(1-(if b then x*s else s)))*
    (5-3*s-2*(if b then x*s else 0)) - (40000:Law)*(x*y)*post x y s*pre x y s

def cut (B : Region) (_ : Unit) :=
  Law.test 192 B (Porch.L (fun s x y => pol x y s false)) &&
  Law.test 192 B (Porch.L (fun s x y => pol x y s true))

def start : Region := ⟨⟨0,31,100⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def tree : Grid Unit :=
  (.split .mass
    (.leaf ())
    (.split .arm
      (.split .arm
        (.leaf ())
        (.split .mass
          (.leaf ())
          (.split .prob
            (.leaf ())
            (.split .arm
              (.leaf ())
              (.split .mass
                (.leaf ())
                (.split .arm
                  (.leaf ())
                  (.leaf ())))))))
      (.split .prob
        (.leaf ())
        (.split .arm
          (.split .mass
            (.leaf ())
            (.split .prob
              (.leaf ())
              (.split .prob
                (.leaf ())
                (.split .prob
                  (.leaf ())
                  (.split .arm
                    (.split .mass
                      (.leaf ())
                      (.leaf ()))
                    (.split .mass
                      (.leaf ())
                      (.leaf ())))))))
          (.split .mass
            (.split .mass
              (.leaf ())
              (.split .mass
                (.leaf ())
                (.leaf ())))
            (.leaf ()))))))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem check : runGrid cut start tree=true := by decide +kernel


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
