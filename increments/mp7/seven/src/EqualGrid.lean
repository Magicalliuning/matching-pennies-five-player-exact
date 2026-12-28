import JoinedNear
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

open FourDim FourDim.Law

inductive Route where
  | short | ex | sm | bad | top | j | k | low | lowc | sqr | half | near

def cpD (x s h : Law) := x*(1-s)+2*(1-x)*h
def cpW (x s : Law) := 1-(2*x-1)*s
def cpT (x s : Law) := x*x*x*cpW x s
def cpJ (x s : Law) := 1-x*x-2*x*x*(1-x)*s
def cpG (x s : Law) := 8*cpT x s*cpJ x s
def cpN (x : Law) := 2*(1-x)
def cpU (x s h q : Law) := cpD x s h*q*q-x*(1-s)
def cpC (x s h : Law) := cpD x s h*(x*cpW x s-cpD x s h*(1-2*(1-x)*s))
def cpR (x s h : Law) := cpW x s*(cpW x s-x*cpD x s h)
def cpA (x s : Law) := 2*(1-x)*cpT x s
def cpB (x s : Law) := x*cpJ x s
def cpE (q : Law) := 50+7*q

def main (x s h q : Law) : Route → Law
  | .short => 619-8000*x*x*cpJ x s
  | .ex => x*s-h
  | .sm => 31-100*s
  | .bad => 0-cpU x s h q
  | .top => cpU x s h q-x*s*cpN x
  | .j => 619*cpD x s h*((3-3*h)*cpR x s h+cpC x s h)-1000*cpG x s*cpR x s h
  | .k => 619*cpD x s h*50*((7-8*h)*cpR x s h+3*cpC x s h)-101*1000*cpG x s*cpR x s h
  | .low => 619*cpD x s h*(100+231*q*q)*(4*cpN x-4*cpU x s h q)-400*1000*cpG x s*cpN x
  | .lowc => 619*cpD x s h*(100+231*q*q)*((4*cpN x-2*cpU x s h q)*(1+x)-2*x*s*cpN x)-
      400*1000*cpG x s*cpN x*(1+x)
  | .sqr => 619*cpD x s h*(1+q)*((9-4*h)*cpN x-14*cpU x s h q)-5*1000*cpG x s*cpN x
  | .half => 619*cpD x s h*(4+3*q)*((9-4*h)*cpN x-7*cpU x s h q)-20*1000*cpG x s*cpN x
  | .near => 7*h-6

def first (x s h q : Law) := 7*cpB x s*cpD x s h*cpE q-50*cpA x s*(12-7*h)
def last (x s h q : Law) := 7*cpA x s*h*(5-q*q)-
  2*(1-x)*x*x*q*cpD x s h*(h-x*s)*cpE q*(5-q*q)-cpB x s*cpD x s h*cpE q*q

def testAt (B : Region) (d : Route) :=
  Law.test 300 B (main left middle right extra d) &&
  (match d with
    | .near => Law.test 300 B (first left middle right extra) &&
      Law.test 300 B (last left middle right extra)
    | _ => true)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
