import GateVary
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}
variable {α β g z A B D l j q : ℝ}

def priorZ (z g q : ℝ) := z-(1-z)*q/g
def priorX (x l q : ℝ) := x*(1-l*q)/(1-q)
def priorY (y l q : ℝ) := y/(1-l*q)
def margin (α β l q : ℝ) := -l^2+(1-α+β)*l-β+α*l^2*q

lemma rate_drop {f : Bool → ℝ} (hg : 0<g) (hm : gauge p r b f = D)
    (hu : f b = D*(1+α*g)) (q : ℝ) :
    rate b f (priorZ (prob (p r.e) b) g q) = D*(1-α*q) := by
  unfold gauge linear at hm
  unfold rate linear priorZ
  apply mul_left_cancel₀ hg.ne'
  linarith only [congrArg (fun a => g*a) hm,congrArg (fun a => q*a) hm,
    congrArg (fun a => q*a) hu,congrArg (fun a => a*f b)
      (mul_div_cancel₀ ((1-prob (p r.e) b)*q) hg.ne'),
    congrArg (fun a => a*f (!b)) (mul_div_cancel₀ ((1-prob (p r.e) b)*q) hg.ne')]

lemma rate_front (h : Direction r t p b x y s g α β)
    (hl : 0<1-l*q) (hq : 0<1-q) :
    priorX x l q * priorY y l q *
      rate b (a r t p b) (priorZ (prob (p r.e) b) g q)=value 7 := by
  have ha : a r t p b b=averageT r t p b*(1+1*g) := by rw [one_mul,h.rise]
  rw [rate_drop h.up rfl ha,h.base.front]
  unfold priorX priorY
  rw [one_mul]
  field_simp
  rfl

lemma change_loss (he : theta x y s=s*((1-y)*α+(1-x)*β))
    (hl : 0<1-l*q) (hq : 0<1-q) (B : ℝ) :
    (1-l*q)*(1-q)*(loss (priorX x l q) (priorY y l q)
      B (y*s*B*(1-α*q)) (x*s*B*(1-β*q))-J x y s*B) =
    x*y*s*B*q^2*margin α β l q := by
  unfold loss priorX priorY J dark span off margin
  unfold theta at he
  have hh :
      1+s*(2-x-y)+s*(y*α+x*β)=s*(1+α+β) := by linarith only [he]
  have h0 := congrArg (fun a => x*y*B*q*(1-l*q)*a) hh
  have h1 : (1-l*q)*(1-q)*loss (priorX x l q) (priorY y l q)
      B (y*s*B*(1-α*q)) (x*s*B*(1-β*q)) =
      ((1-l*q)*(1-q)-x*y*(1-l*q))*B -
      x*y*s*B*((1-l*q)*(1-l*q-y)*(1-α*q) + (1-q-x*(1-l*q))*(1-β*q)) := by
    unfold loss priorX priorY span
    field_simp
    ring
  unfold loss priorX priorY span at h1
  linarith only [h1,h0]

lemma Direction.bound (h : Direction r t p b x y s g α β)
    (hl : 0<1-l*q) (hq : 0<1-q) (hu : 0<q)
    (hx : priorX x l q∈Set.Ioo (0:ℝ) 1) (hy : priorY y l q∈Set.Ioo (0:ℝ) 1)
    (hz : priorZ (prob (p r.e) b) g q∈Set.Ioo (0:ℝ) 1) :
    margin α β l q ≤ 0 := by
  have hh := h.optimal _ hx _ hy _ hz (rate_front h hl hq)
  rw [rate_drop h.up h.base.bright h.lift,rate_drop h.up h.base.dull h.more,h.base.back] at hh
  have hh' := mul_nonpos_of_nonneg_of_nonpos (mul_pos hl hq).le (sub_nonpos.mpr hh)
  have h0 := mul_pos (mul_pos (mul_pos (mul_pos h.base.xpos.1 h.base.ypos.1)
    h.base.range.1) h.base.bpos) (pow_pos hu 2)
  apply nonpos_of_mul_nonpos_right _ h0
  rw [←change_loss h.balance hl hq]
  exact hh'


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
