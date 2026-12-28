import PorchLine
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes
open Cubes.Law

def polyW (s x y : Law) := 1-s*x*y
def polyJ (s x y : Law) := 1-s^2*x*y*(3-s*x-s*y)
def polyZ (s x y : Law) := 8*s^3*x*y*polyJ s x y
def polyB (s x y : Law) := 1-s^2*x*(1-s*y)*(1-y)
def polyG (s x y : Law) (k a c d : ℕ) :=
  num k*(num d-num c*x)*polyW s x y+
    num a*(1-y)*((num d-num c)*polyW s x y+num c*(1-x))
def polyE (s x y : Law) := 1000*polyW s x y+3500*(1-y)*(1-s*y)
def polyT (s x y : Law) :=
  polyB s x y^2-s^2*x*y*polyB s x y*(3-s*y)+s^3*x*y*x

def frontA (s x y : Law) :=
  (619:Law)*500*polyG s x y 5 2 1 2-(514:Law)*5*polyZ s x y*(1000*polyW s x y)
def frontB (s x y : Law) :=
  (619:Law)*polyG s x y 5 2 1 2-5*polyZ s x y*(1000*polyW s x y)*(1+(1-x)^2)
def frontC (s x y : Law) :=
  (619:Law)*500*polyG s x y 4 3 1 2-(514:Law)*4*polyZ s x y*(1067*polyW s x y)
def frontD (s x y : Law) :=
  (619:Law)*500*polyG s x y 1 2 1 2-514*polyZ s x y*polyE s x y
def frontE (s x y : Law) :=
  (619:Law)*1000*polyG s x y 1 2 0 1-655*polyZ s x y*polyE s x y
def reach (s x y : Law) (c d : ℕ) :=
  1000*y^2*polyG s x y 1 2 c d*polyT s x y -
    polyE s x y*polyJ s x y*polyB s x y^2*(num d*y*polyB s x y-num c*x)

def crossing (s x y : Law) := y*polyB s x y-x
def border (s y : Law) := 3*s*y-2

inductive Route where
  | a | b | c | d | e | f | near

inductive Branch where
  | node : Route → Branch
  | fork : Petal.Coord → Branch → Branch → Branch

def shift (B : Region) (coord : Petal.Coord) (side : Bool) : Region :=
  let g := if side then Petal.Segment.R else Petal.Segment.L
  match coord with
  | .prob => {B with x:=g B.x}
  | .arm => {B with y:=g B.y}
  | _ => {B with z:=g B.z}

def boundary (B : Region) :=
  decide (B.x.scale ≤ 2*B.x.small) && decide (25*B.x.great ≤ 17*B.x.scale) &&
  decide (97*B.y.scale ≤ 100*B.y.small) && decide (97*B.z.scale ≤ 100*B.z.small)

def L (f : Law → Law → Law → Law) := f left (middle*right) right

def direct (B : Region) (f : Law → Law → Law → Law) := Law.test 320 B (L f)
def swing (B : Region) (k m : ℕ) := Law.test 610 B (L (fun s x y => reach s x y k m))

def ready (B : Region) : Route → Bool
  | .a => direct B frontA
  | .b => direct B frontB
  | .c => direct B frontC
  | .d => direct B frontD
  | .e => direct B (fun s _ y => border s y) && direct B crossing &&
      swing B 11 50 && direct B frontE
  | .f => direct B (fun s _ y => border s y) && direct B crossing &&
      swing B 11 50 && swing B 0 1
  | .near => boundary B

def verify (B : Region) : Branch → Bool
  | .node r => ready B r
  | .fork d l r => verify (shift B d false) l && verify (shift B d true) r

def unit : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩

def central : Region := ⟨⟨50,68,100⟩,⟨97,100,100⟩,⟨97,100,100⟩⟩

def plane (s x y u v : Law) :=
  (20*(1-s^2)-2*s^2*x*y*(1+u)*(1+9*v)*(1-s))*(2-x)*(5+2*(1-y))*5 -
    polyJ s x y*(25+12*(1-u))*(2-v)*20
def corner (i j : Bool) := L (fun s x y =>
    plane s x y (if i then y else 1) (if j then x else 1))

set_option maxHeartbeats 1500000 in
theorem central_check :
    Law.test 320 central (corner false false) && Law.test 320 central (corner false true) &&
      Law.test 320 central (corner true false) && Law.test 320 central (corner true true) := by
  decide +kernel

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
