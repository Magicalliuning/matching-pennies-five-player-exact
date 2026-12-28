import PetalGrid4
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Pack
open Pack.Poly

lemma values (b : Band) (p : Cert) :
    (b.lo:ℝ)=precision*b.a ∧ (b.hi:ℝ)=precision*b.d ∧ (b.tilt:ℝ)=precision*b.c ∧
    (p.rate:ℝ)=precision*p.A ∧ (p.cap:ℝ)=precision*p.B ∧
    (p.blend:ℝ)=precision*p.T ∧ (p.tangent:ℝ)=precision*p.H := by
  simp only [Band.a,Band.d,Band.c,Cert.A,Cert.B,Cert.T,Cert.H,mul_div_cancel₀ _ precision_pos.ne',
    and_self]

def scale (R S W Z : ℝ) := 1000*precision*R^5*S^9*(precision^8*W^3*Z^8)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
lemma bridge (b : Band) (d : Cert) (H R A S M W N Z : Poly)
    (r s x z e f p q : ℝ)
    (h1 : eval e f H=eval e f R*r) (h2 : eval e f A=eval e f S*s)
    (h3 : eval p q M=eval p q W*x) (h4 : eval p q N=eval p q Z*z) :
    Tensor.eval e f p q (matrix b d H R A S M W N Z)=
      scale (eval e f R) (eval e f S) (eval p q W) (eval p q Z)*result b d s r x z := by
  obtain ⟨ha,hd,hc,hA,hB,hT,hH⟩ := values b d
  simp only [matrix,Tensor.minus,Tensor.eval,Poly.minus,Poly.power,
    eval,ha,hd,hc,hA,hB,hT,hH,h1,h2,h3,h4,
    show (grid:ℝ)=precision from rfl,Nat.cast_ofNat]
  let R' := eval e f R
  let S' := eval e f S
  let W' := eval p q W
  let Z' := eval p q Z
  have hl : R'*S'^3-R'*r*(S'*s)^2*(2*S'-S'*s)=R'*S'^3*low s r := by
    unfold low;ring
  have hj : R'^2*S'^3-R'*r*(S'*s)^2*(3*R'*S'-S'*s*(R'+R'*r))=R'^2*S'^3*tail s r := by
    unfold tail;ring
  have hg : 8*(R'*r)*(S'*s)^3*(R'^2*S'^3*tail s r)=R'^3*S'^6*gain s r := by
    unfold gain;ring
  have hf : (precision-precision*b.c)*(2*precision*W'-(precision+precision*b.c)*(W'*x)) =
      precision^2*W'*denum b.c x := by unfold denum;ring
  have hn : 2*(precision*d.H)*(precision^2*W'*denum b.c x)=
      precision^3*W'*normal b d x := by unfold normal;ring
  have hu : W'*x*(Z'^4-(Z'*z)^4)=W'*Z'^4*unitMass x z := by unfold unitMass;ring
  have hm : (precision-precision*d.T)*(precision*b.a)*W'*Z'^4+
      precision*(precision*d.T)*(W'*Z'^4*unitMass x z) =
      precision^2*W'*Z'^4*mid b d x z := by unfold mid;ring
  have hw : (W'-W'*x)*(Z'^4-(Z'*z)^4)+
      W'*x*(Z'*z*Z'^3+(Z'*z)^2*Z'^2+(Z'*z)^3*Z'+(Z'*z)^4)=W'*Z'^4*fee x z := by
    unfold fee rad;ring
  have hp : (Z'^4-(Z'*z)^4)*(precision^3*W'*Z'^4-precision*b.c*(precision^2*W'*Z'^4*mid b d x z))*
      (precision*W'-precision*b.c*(W'*x))*
      (precision^4*(W'*x)+(precision*d.H)^2*(precision^2*W'*denum b.c x)) =
        precision^8*W'^3*Z'^8*major b d x z := by unfold major;ring
  dsimp only [R',S',W',Z'] at hl hj hg hf hn hu hm hw hp
  simp only [hl,hj,hg,hf,hn,hu,hm,hw,hp]
  unfold result scale target tax
  ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
