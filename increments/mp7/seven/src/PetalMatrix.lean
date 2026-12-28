import PetalBox
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Pack
open Pack.Poly

def matrix (b : Band) (d : Cert) (H R A S x X' z Z : Poly) : Tensor :=
  let T := const grid
  let c := const b.tilt
  let p := const d.tangent
  let j := const d.blend
  let r := const d.rate
  let w := const d.cap
  let L := R*S^3-H*A^2*(2*S-A)
  let J := R^2*S^3-H*A^2*(3*R*S-A*(R+H))
  let G := 8*H*A^3*J
  let A₀ := 619*(T*R-c*H)*L*R^3*S^6
  let A₁ := 1000*T*R*G*L
  let A₂ := 1000*T*H*G*L
  let A₃ := 1000*T*R*G*(S-A)*A^2*H
  let F := (T-c)*(2*T*X'-(T+c)*x)
  let K := Z^4-z^4
  let U := x*K
  let C := (X'-x)*K+x*(z*Z^3+z^2*Z^2+z^3*Z+z^4)
  let V := T*X'-c*x
  let M := (T-j)*const b.lo*X'*Z^4+T*j*U
  let D := T^3*X'*Z^4-c*M
  let E := T^4*x+p^2*F
  let normalizer := 2*p*F
  let P₀ := normalizer*T^5*(X')^2*Z^8
  let P₁ := K*D*V*E+normalizer*T^3*X'*Z^4*(w*(const b.hi*X'*Z^4-T*U)-r*T*U)
  let P₂ := normalizer*r*T^4*(X')^2*Z^8
  let P₃ := normalizer*r*T^4*X'*Z^4*C
  Tensor.term A₀ P₀ - Tensor.term A₁ P₁ - Tensor.term A₂ P₂ - Tensor.term A₃ P₃

def data (B : Box) (b : Band) (d : Cert) :=
  matrix b d (B.r.num X) (B.r.den X) (B.s.num Y) (B.s.den Y)
    (B.x.num X) (B.x.den X) (B.z.den Y-B.z.num Y) (B.z.den Y)

def format : Pack.Format := ⟨448,6,60,4,36⟩

inductive Tree where
  | witness : Cert → Tree
  | fork : Coord → Tree → Tree → Tree

def verify (b : Band) (B : Box) : Tree → Bool
  | .witness d => d.valid && Tensor.test format (data B b d)
  | .fork e l r => verify b (B.half e false) l && verify b (B.half e true) r

def denum (c x : ℝ) := (1-c)*(2-(1+c)*x)
def unitMass (x z : ℝ) := x*(1-z^4)
def mid (b : Band) (d : Cert) (x z : ℝ) :=
  (1-d.T)*b.a+d.T*unitMass x z
def normal (b : Band) (d : Cert) (x : ℝ) := 2*d.H*denum b.c x
def major (b : Band) (d : Cert) (x z : ℝ) :=
  (1-z^4)*(1-b.c*mid b d x z)*(1-b.c*x)*(x+d.H^2*denum b.c x)
def tax (s h : ℝ) := (1-s)*s^2*h

def result (b : Band) (d : Cert) (s h x z : ℝ) :=
  target*(1-b.c*h)*low s h*normal b d x -
    gain s h*low s h*(major b d x z+
      normal b d x*(d.B*(b.d-unitMass x z)-d.A*unitMass x z)) -
    gain s h*low s h*h*(normal b d x*d.A) -
    gain s h*tax s h*(normal b d x*d.A*fee x z)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
