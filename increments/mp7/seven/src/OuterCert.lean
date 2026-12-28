import HarmonicResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
open Cubes Cubes.Law

def window (a b : ℕ) : Region :=
  ⟨⟨63999,65000,100000⟩,⟨63999,65000,100000⟩,⟨a,b,1000⟩⟩

def fee (x y t : Law) := 8*x*y*t*(1000*(1-x*y)-997*x*y*(2-x-y))

def tilt (x y t : Law) :=
  let A := 400*t-1
  619*A*(12*A-5*399*x-2*399*y)-5*fee x y t*(A^2+(A-399*x)^2)

def outer (x y t : Law) :=
  let A := 400*t-1
  619*50*((7*A-4*399*(x+y))*t*(t-x*y)*1000+3*A*x*y*(1000*(t-1)+997*(2-x-y)))-
    101*fee x y t*1000*A*t*(t-x*y)

set_option maxHeartbeats 1500000 in
theorem inside : Law.test 384 (window 665 730) (tilt left middle right)=true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem outside : Law.test 384 (window 730 1000) (outer left middle right)=true := by
  decide +kernel

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
