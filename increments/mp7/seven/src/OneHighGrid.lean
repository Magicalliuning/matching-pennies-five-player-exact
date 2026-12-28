import BoxSplit
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

open FourDim FourDim.Law

inductive Route where
  | half | low | none | small | middleH | tangent

def polyD (s x y h : Law) := x*y*(1-s)+x*(1-y)*h+y*(1-x)
def polyU (s x y : Law) := x*y*(1-(x+y-1)*s)
def polyX (s x y : Law) := x*y*polyU s x y
def polyJ (s x y : Law) := 1-x*y-(2-x-y)*(x*y*s)
def polyA (s x y : Law) := 2*(1-x)*polyX s x y
def polyB (s x y : Law) := x*polyJ s x y
def polyV (x : Law) := x*(1-x*x)
def polyT (s x y : Law) := 8*polyX s x y*polyJ s x y
def polyG (s x y h z : Law) :=
  (3*polyD s x y h+5*polyU s x y-8*polyD s x y h*z)*(3-(x+y)*s-(2-h)*z)
def highPay (s x y h : Law) := 619*(3-h)*polyD s x y h-2000*polyT s x y
def lowPay (s x y h z : Law) := 619*polyG s x y h z-9000*polyT s x y*(1-z)^2
def testA (s x y h z : Law) :=
  (polyV x-polyB s x y)*polyG s x y h z - polyA s x y*9*(1-z)^2
def testB (s x y h z : Law) :=
  (polyV x*polyD s x y h-polyA s x y)*polyG s x y h z -
    polyD s x y h*polyB s x y*polyD s x y h*9*(1-z)^2

def map (f : Law → Law → Law → Law → Law) := f left (middle*right) right extra
def edges (B : Region) (P : Law → Law → Law → Law → Law → Law) :=
  Law.test 330 B (map (fun s x y h => P s x y h 0)) &&
  Law.test 330 B (map (fun s x y h => P s x y h (x*s)))

def testAt (B : Region) : Route → Bool
  | .half => Law.test 330 B (map highPay)
  | .low => edges B lowPay
  | .none => Law.test 140 B (map (fun s _ y h => y*s-h))
  | .small => Law.test 140 B (map (fun s _ _ _ => 31-100*s))
  | .middleH => Law.test 140 B (map (fun _ x y _ => x+y-1)) &&
      Law.test 140 B (map (fun _ _ _ h => 39-100*h))
  | .tangent => edges B testA && edges B testB


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
