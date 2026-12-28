import WingRows
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Near (p u : Bias) (r : Triangle) (a : Axis) :=
  ∀ d, d≠r.d → d≠r.e → d≠r.f → d≠a → u d=p d

def Independent (r : Triangle) (g : Kernel) := ∀ a ∈ internal r.team, Ignores g a

variable {p u : Bias} {a : Axis} {r : Triangle} {b : Bool} {f g : Kernel}

lemma Independent.mul (h : Independent r f) (k : Independent r g) :
    Independent r (fun x => f x*g x) := by
  intro d hd x y he
  dsimp only
  rw [h _ hd _ _ he,k _ hd _ _ he]

lemma Independent.rim (p : Bias) (b : Bool) (r : Triangle) :
    Independent r (stamp b (Wire.rim p r)) := by
  intro d hd x y he
  apply stamp_read
  intro e h
  exact he e (fun heq => Finset.disjoint_left.mp (rim_far p r) h (heq.symm ▸ hd))

lemma Independent.outside (t : Tab) (b : Bool) (r : Triangle) :
    Independent r (raw t b r.teamᶜ) := by
  intro d hd
  apply (raw_sees _ _ _).omit
  exact Finset.disjoint_left.mpr fun _ hh hu =>
    (Finset.mem_compl.mp hh) ((Finset.mem_filter.mp hd).2 hu)

lemma Near.val (n : Near p u r a) :
    u=Function.update (Function.update (Function.update (Function.update p a (u a))
      r.f (u r.f)) r.e (u r.e)) r.d (u r.d) := by
  funext d
  by_cases hd : d=r.d
  · subst d;rw [Function.update_self]
  rw [Function.update_of_ne hd]
  by_cases he : d=r.e
  · subst d;rw [Function.update_self]
  rw [Function.update_of_ne he]
  by_cases hf : d=r.f
  · subst d;rw [Function.update_self]
  rw [Function.update_of_ne hf]
  by_cases ha : d=a
  · subst d;rw [Function.update_self]
  rw [Function.update_of_ne ha]
  exact n _ hd he hf ha

lemma Near.average (n : Near p u r a) (hg : Independent r g) (b : Bool) :
    avg u g =
      (1-prob (u a) b)*avg (pin p a (!b)) g + prob (u a) b*avg (pin p a b) g := by
  have he : avg u g=avg (Function.update p a (u a)) g := by
    conv_lhs => rw [n.val]
    rw [(hg _ r.in_team.1).change,(hg _ r.in_team.2.1).change,(hg _ r.in_team.2.2).change]
  have hh (x) : pin (Function.update p a (u a)) a x=pin p a x := by simp [pin]
  rw [he,avg_split (Function.update p a (u a)) a,Function.update_self,hh,hh]
  cases b <;> simp [prob,add_comm]

lemma block_out (t : Tab) (u : Bias) (b : Bool) (S : Team) :
    winMass t b u = avg u (fun z => block t u b S z * raw t b Sᶜ z) := by
  have hs : Disjoint S Sᶜ := Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_compl.mp hj) hi
  have he : Sees ∅ (fun _ => 1) := fun _ _ _ => rfl
  have h := block_pull t u b hs (Finset.disjoint_empty_right S) (raw_sees t b Sᶜ) he
  have hr (z) : raw t b S z * raw t b Sᶜ z=win t b z := by
    rw [raw,raw,←Finset.prod_union hs,Finset.union_compl]
    rfl
  simpa only [mul_one,hr,winMass] using h

namespace Wing
variable (h : Wing p r a)

def rem (p : Bias) (r : Triangle) (b c : Bool) := raw (coded p b) c r.teamᶜ
def enabled (p : Bias) (r : Triangle) (b c : Bool) : Kernel :=
  fun z => stamp b (rim p r) z * rem p r b c z
def coef (p : Bias) (r : Triangle) (a : Axis) (b c : Bool) :=
  avg (pin p a b) (enabled p r b c)
def A (p : Bias) (r : Triangle) (a : Axis) (b : Bool) :=
  avg (pin p a (!b)) (rem p r b (!b))
def B (p : Bias) (r : Triangle) (a : Axis) (b : Bool) :=
  A p r a b - avg (pin p a b) (rem p r b (!b))

def plus (K s t z q : ℝ) := K*q*s*t*z
def minus (U V C s t z q : ℝ) :=
  (1-z*(s+t-s*t))*(U-q*V)-q*C*s*t*(1-z)

include h in
lemma enabled_average (n : Near p u r a) (b c : Bool) :
    avg u (enabled p r b c)=prob (u a) b * coef p r a b c := by
  have hi : Independent r (enabled p r b c) :=
    (Independent.rim p b r).mul (Independent.outside (coded p b) c r)
  have hf : avg (pin p a (!b)) (enabled p r b c) = 0 := by
    unfold avg
    apply Finset.sum_eq_zero
    intro z _
    rcases (mass_good (pin p a (!b)) z).eq_or_lt with hz|hz
    · rw [←hz,zero_mul]
    have hx : z a≠b := by rw [support_pin_eq hz];cases b <;> decide
    have hg : stamp b (rim p r) z=0 :=
      Finset.prod_eq_zero h.in_rim (by simp [lamp,hx])
    rw [enabled,hg,zero_mul,mul_zero]
  rw [n.average hi b,hf,mul_zero,zero_add]
  rfl

include h in
lemma columns (n : Near p u r a) (b : Bool) :
    winMass (coded p b) b u =
      plus (coef p r a b b) (prob (u r.d) b) (prob (u r.f) b) (prob (u r.e) b) (prob (u a) b) ∧
    winMass (coded p b) (!b) u =
      minus (A p r a b) (B p r a b) (coef p r a b (!b))
        (prob (u r.d) b) (prob (u r.f) b) (prob (u r.e) b) (prob (u a) b) := by
  let s := prob (u r.d) b
  let t := prob (u r.f) b
  let z := prob (u r.e) b
  let q := prob (u a) b
  have hf : avg u (rem p r b (!b))=A p r a b-q*B p r a b := by
    rw [n.average (show Independent r (rem p r b (!b)) from Independent.outside _ _ _) b]
    unfold B A q
    ring
  constructor
  · rw [block_out _ _ _ r.team]
    have he (x : Roll) :
        block (coded p b) u b r.team x * raw (coded p b) b r.teamᶜ x =
          (s*z*t)*enabled p r b b x := by
      rw [h.bright]
      unfold s z t enabled rem
      ring
    rw [funext he,avg_left,h.enabled_average n b b]
    unfold plus s z t
    ring
  · rw [block_out _ _ _ r.team]
    have he (x : Roll) :
        block (coded p b) u (!b) r.team x * raw (coded p b) (!b) r.teamᶜ x =
          dark s z t * rem p r b (!b) x - (s*t*(1-z))*enabled p r b (!b) x := by
      rw [h.shade]
      unfold s z t enabled rem
      ring
    rw [funext he,avg_sub,avg_left,avg_left,h.enabled_average n b (!b),hf]
    unfold minus dark s z t q
    ring

end Wing
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
