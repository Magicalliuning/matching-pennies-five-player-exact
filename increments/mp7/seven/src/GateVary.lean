import GateTrial
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

def rate (b : Bool) (f : Bool → ℝ) (z : ℝ) := linear (f b) (f (!b)) z

def loss (x y B U V : ℝ) := span x y*B-x*(1-y)*U-y*(1-x)*V

def Optimal (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  ∀ x∈Set.Ioo (0:ℝ) 1, ∀ y∈Set.Ioo (0:ℝ) 1, ∀ z∈Set.Ioo (0:ℝ) 1,
     x*y*rate b (a r t p b) z = value 7 →
       loss x y (back t p b r.teamᶜ) (rate b (u r t p b) z) (rate b (v r t p b) z) ≤ value 7

lemma route_pay (r : Triangle) (ht : Admissible t) (b : Bool) (p : Bias) (l m n : I) :
    let q := route r p l m n
    let x := prob (q r.d) b
    let y := prob (q r.f) b
    let z := prob (q r.e) b
    winMass (decorate r t b) b q=x*y*rate b (a r t p b) z ∧
    winMass (decorate r t b) (!b) q=loss x y (back t p b r.teamᶜ)
      (rate b (u r t p b) z) (rate b (v r t p b) z) := by
  let q := route r p l m n
  have hb := Independent.outside t (!b) r
  have hL (c : Bool) := outer_ignore (mode r ht b c).left
  have hR (c : Bool) := outer_ignore (mode r ht b c).right
  have hu (c : Bool) : u r t q b c=u r t p b c :=
    same_mean ((hL c).mul hb) p l m n
  have hv (c : Bool) : v r t q b c=v r t p b c :=
    same_mean ((hR c).mul hb) p l m n
  have ha (c : Bool) : a r t q b c=a r t p b c :=
    same_mean (((hL c).mul (hR c)).mul (Independent.outside t b r)) p l m n
  have he : back t q b r.teamᶜ=back t p b r.teamᶜ := same_mean hb p l m n
  change winMass _ b q=_ ∧ winMass _ (!b) q=_
  rw [split_column r q _ b,split_column r q _ (!b)]
  unfold gauge linear rate loss span
  simp only [child_pos r ht,child_neg r ht,ha,hu,hv,he,linear,Bool.not_not,inv_prob]
  unfold q
  constructor <;> ring

theorem Live.optimal (h : Live p t r b) (ht : Least p t (value 7) w) :
    Optimal r t p b := by
  obtain ⟨w',ht',_⟩ := h.replace ht
  intro x hx y hy z hz hv
  obtain ⟨l,m,n,hq,hl,hm,hn⟩ := h.install hx hy hz
  have hh := route_pay r ht.admissible b p l m n
  dsimp only at hh
  rw [hl,hm,hn] at hh
  rw [←hh.2]
  exact no_strict ht' hq (hh.1.trans hv)

variable {α β g z A B : ℝ}

structure Direction (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y s g α β : ℝ) : Prop where
  base : Booking r t p b x y s
  axis : r.e∈live p
  up : 0<g
  L0 : 0≤α
  R0 : 0≤β
  rise : a r t p b b=averageT r t p b*(1+g)
  lift : u r t p b b=y*s*back t p b r.teamᶜ*(1+α*g)
  more : v r t p b b=x*s*back t p b r.teamᶜ*(1+β*g)
  balance : theta x y s=s*((1-y)*α+(1-x)*β)
  optimal : Optimal r t p b

lemma growth {D E : ℝ} (h : 0<D) (hh : D≤E) (hg : 0<g) :
    ∃ α, 0≤α ∧ E=D*(1+α*g) := by
  have hu : 0≤E/D-1 := sub_nonneg.mpr ((one_le_div h).mpr hh)
  exact ⟨_,div_nonneg hu hg.le,by rw [div_mul_cancel₀ _ hg.ne',add_sub_cancel,
    mul_div_cancel₀ _ h.ne']⟩

lemma make_balance (hx : 0<x) (hy : 0<y) (ha : 0<A) (hb : 0<B) (hg : 0<g)
    (he : theta x y s*(x*y*(A*(1+g)))*B =
      A*(x*y*(1-s)*B + x*(1-y)*(y*s*B*(1+α*g))+y*(1-x)*(x*s*B*(1+β*g)))) :
    theta x y s = s*((1-y)*α+(1-x)*β) := by
  unfold theta at he ⊢
  apply mul_left_cancel₀ (show x*y*A*B*g≠0 by positivity)
  linarith only [he]

theorem Live.direction (h : Live p t r b) (ht : Least p t (value 7) w)
    (H : Booking r t p b x y s) (e : Entries r t p b x y d) :
    ∃ g α β, Direction r t p b x y s g α β := by
  obtain ⟨g,hg,ha⟩ := growth H.apos (h.top ht).le (by norm_num : (0:ℝ)<1)
  rw [mul_one] at ha
  have hp : 0<g := by
    rcases hg.eq_or_lt with he|he
    · rw [←he,add_zero,mul_one] at ha
      exact ((h.top ht).ne ha.symm).elim
    exact he
  have hu : u r t p b (!b)≤u r t p b b :=
    avg_mono p (fun z => mul_le_mul_of_nonneg_right (LR r e.adm b (!b) z).1 (raw_nn _ _ _ z))
  have hv : v r t p b (!b)≤v r t p b b :=
    avg_mono p (fun z => mul_le_mul_of_nonneg_right (LR r e.adm b (!b) z).2 (raw_nn _ _ _ z))
  obtain ⟨α,hα,h1⟩ := growth (mul_pos (mul_pos H.ypos.1 H.range.1) H.bpos)
    (H.bright.ge.trans (gauge_cap p r b hu).2) hp
  obtain ⟨β,hβ,h2⟩ := growth (mul_pos (mul_pos H.xpos.1 H.range.1) H.bpos)
    (H.dull.ge.trans (gauge_cap p r b hv).2) hp
  refine ⟨g,α,β,H,e.zv,hp,hα,hβ,ha,h1,h2,?_,h.optimal ht⟩
  have hr := H.axis_one e b
  rw [ha,h1,h2] at hr
  exact make_balance H.xpos.1 H.ypos.1 H.apos H.bpos hp hr


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
