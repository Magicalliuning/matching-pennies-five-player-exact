import JointWeight
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {S : Team}
  {F G L R : Kernel} {d e m n D K A X Y B q h k l c a u v : ℝ}

def charge (a u B x y h k J C : ℝ) :=
  9/5*B-2/5*(h+k)-7/5*(a*x+u*y)+(a*u+2/5*(a+u))*J+4/25*(B-h-k+C)

lemma point (ha : Balances a u c) {f g l r : ℝ}
    (hl : 0≤l) (hr : 0≤r) (hf : l≤f) (hg : r≤g) :
    charge a u 1 l r f g (l*r) (f*g) ≤ (1-a*l+2/5*(1-f))*(1-u*r+2/5*(1-g)) := by
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg ha.2.1.1 hr),
    mul_le_mul_of_nonneg_left hg (mul_nonneg ha.1.1 hl)]

lemma money (ha : Balances a u c) (V : Kernel)
    (hl : ∀ z, 0≤L z) (hr : ∀ z, 0≤R z) (hf : ∀ z, L z≤F z) (hg : ∀ z, R z≤G z)
    (hv : ∀ z, 0≤V z) (p : Bias) :
    charge a u (avg p V) (avg p (pair L V)) (avg p (pair R V))
      (avg p (pair F V)) (avg p (pair G V)) (avg p (pair (pair L R) V))
      (avg p (pair (pair F G) V)) ≤
      avg p (pair (pair (untaxed a F L) (untaxed u G R)) V) := by
  let Z (z : Roll) := charge a u (V z) (pair L V z) (pair R V z) (pair F V z) (pair G V z)
    (pair (pair L R) V z) (pair (pair F G) V z)
  apply le_trans (b:=avg p Z)
  · exact le_of_eq (by simp only [Z,charge,avg_add,avg_sub,avg_left])
  apply avg_mono
  intro z
  unfold Z pair untaxed charge
  have hh := point ha (hl z) (hr z) (hf z) (hg z)
  unfold charge at hh
  linarith only [mul_le_mul_of_nonneg_right hh (hv z)]

def bill (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (a u : ℝ) :=
  charge a u (back t p b r.teamᶜ) (Channel.u r t p b (!b)) (Channel.v r t p b (!b))
    (Channel.u r t p b b) (Channel.v r t p b b)
    (Channel.jointPay r t p b (!b)) (Channel.jointPay r t p b b)

lemma unpay (h : Uses (internal S)ᶜ F) (h' : Uses (internal S)ᶜ L) (a : ℝ) :
    Uses (internal S)ᶜ (untaxed a F L) := by
  intro x y he
  rw [untaxed,untaxed,h _ _ he,h' _ _ he]

lemma weaken (h : Uses (internal S)ᶜ F) (h' : Uses (internal S)ᶜ G) :
    Uses (internal S)ᶜ (pair F G) := by
  intro x y he
  rw [pair,pair,h _ _ he,h' _ _ he]

def width (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :=
  Real.sqrt (avg p (Channel.L r t b c)*avg p (Channel.R r t b c))

lemma width_sq (r : Triangle) (ht : Admissible t) (p : Bias) (b j : Bool) :
    width r t p b j ^2=avg p (Channel.L r t b j)*avg p (Channel.R r t b j) := by
  have hc := Channel.mode r ht b j
  exact Real.sq_sqrt (mul_nonneg (Soft.avg_unit _ (binary_unit hc.gx.1)).1
    (Soft.avg_unit _ (binary_unit hc.gy.1)).1)

lemma right_pay (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (ha : Balances a u c) :
    let D := width r t p b (!b)
    let E := width r t p b b
    bill r t p b a u ≤ (2-E-c*D)*(1-rest t p b r.team)^2 := by
  have hi := Channel.mode r ht b b
  have lo := Channel.mode r ht b (!b)
  have he := pair_bound p ha hi.gx.1 hi.gy.1 lo.gx.1 lo.gy.1
    (Channel.gate_le r ht b r.i) (Channel.gate_le r ht b r.j)
    (width_sq r ht p b (!b)) (width_sq r ht p b b)
  have hn := negative_bound p hi.disjoint hi.left lo.left hi.right lo.right he.2
  have hp := TwoHigh.push (r:=r) hn he.1
    (weaken (unpay hi.private.1 lo.private.1 _) (unpay hi.private.2 lo.private.2 _)) t (!b)
  rw [rest_flip _ _ _ r.team_card] at hp
  exact (money ha (raw t (!b) r.teamᶜ) (fun z => (lo.gx.range z).1) (fun z => (lo.gy.range z).1)
    (Channel.gate_le r ht b r.i) (Channel.gate_le r ht b r.j) (raw_nn _ _ _) p).trans hp


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
