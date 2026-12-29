import ResidualWitness
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

def mass3 (x y z : ℝ) (a b c : Bool) :=
  x*y*z+(if a then 0 else (1-x)*y*z)+(if b then 0 else (1-y)*x*z)+
    (if c then 0 else (1-z)*x*y)
def skew (x : ℝ) := (22*x-3)/16
def denom (x y z : ℝ) (a b c : Bool) :=
  (if a then skew x else 1)*(if b then skew y else 1)*(if c then skew z else 1)

open Cubes Cubes.Law

def f (x y z : Law) (a b c : Bool) :=
  x*y*z+(if a then 0 else (1-x)*y*z)+(if b then 0 else (1-y)*x*z)+
    (if c then 0 else (1-z)*x*y)
def g (x y z : Law) (a b c : Bool) :=
  (if a then 22*x-3 else 16)*(if b then 22*y-3 else 16)*(if c then 22*z-3 else 16)
def bound (a b c d e l : Bool) :=
  619^2*g left middle right a b c*g (1-left) (1-middle) (1-right) d e l-
    4000000*4096^2*(f left middle right a b c)^2*(f (1-left) (1-middle) (1-right) d e l)^2
def region : Region := ⟨⟨333,667,1000⟩,⟨333,667,1000⟩,⟨333,667,1000⟩⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 3000 in
theorem cert (a b c d e l : Bool) : Law.test 320 region (bound a b c d e l)=true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases l <;> decide +kernel

def Mid (x : ℝ) := x∈Set.Icc (1/3:ℝ) (2/3)

lemma ef (P : Point) (x y z : Law) (a b c : Bool) :
    eval P (f x y z a b c) = mass3 (eval P x) (eval P y) (eval P z) a b c := by
  cases a <;> cases b <;> cases c <;> simp only [f,mass3,Bool.false_eq_true,↓reduceIte,
    Law.minus,Law.eval,Nat.cast_zero,Nat.cast_one]

lemma eg (P : Point) (x y z : Law) (a b c : Bool) :
    eval P (g x y z a b c) = 4096*denom (eval P x) (eval P y) (eval P z) a b c := by
  cases a <;> cases b <;> cases c <;> simp only [g,denom,skew,Bool.false_eq_true,↓reduceIte,
    Law.minus,Law.eval,Nat.cast_ofNat] <;> ring

lemma certificate {x y z : ℝ} (hx : Mid x) (hy : Mid y) (hz : Mid z)
    (a b c d e l : Bool) :
    4*(mass3 x y z a b c)^2*(mass3 (1-x) (1-y) (1-z) d e l)^2 ≤
    (619/1000)^2*denom x y z a b c*denom (1-x) (1-y) (1-z) d e l := by
  have hp : Law.on region ⟨x,y,z⟩ := by
    norm_num [Law.on,region,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]
  have hh := Law.nonneg hp (cert a b c d e l)
  simp only [bound,Law.minus,Law.power,ef,eg,Law.eval,Nat.cast_one,Nat.cast_ofNat] at hh
  linarith only [hh]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Majority
