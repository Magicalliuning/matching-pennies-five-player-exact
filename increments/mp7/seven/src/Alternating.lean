import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Alternating the parameters of two two-edge matchings. This scalar
comparison is independent of team size and of the exterior probability law. -/
namespace SharedDice.Alternating
noncomputable section

abbrev Four := Bool → Bool → Bool → Bool → ℝ

def mean (p : ℝ) (f : Bool → ℝ) := p*f true+(1-p)*f false
def quad (x y u v : ℝ) (f : Four) :=
  mean x fun i => mean y fun j => mean u fun k => mean v fun l => f i j k l

def corner (f : Bool → Bool → ℝ) :=
  f true true-f true false-f false true+f false false

structure Good (f : Four) : Prop where
  left : ∀ i j, f i j false false=f false false false false
  right : ∀ k l, f false false k l=f false false false false
  side₁ : 0≤corner (f true false)
  side₂ : 0≤corner (f false true)

def tilt (x y u v : ℝ) (f : Four) :=
  x*y*(u*corner (fun i j => f i j true false)+v*corner (fun i j => f i j false true))

def bend (x y u v : ℝ) (f : Four) :=
  u*v*(x*corner (f true false)+y*corner (f false true))

variable {x y u v t a b : ℝ} {f : Four}

/- The only nonconstant Laurent coefficients have exponents 1 and -1. -/
set_option maxHeartbeats 1600000 in
lemma expand (hf : Good f) (ht : 0<t) (x y u v : ℝ) :
    t*(quad (x*t) (y*t) (u/t) (v/t) f - quad x y u v f) =
      (t-1)*(t*tilt x y u v f-bend x y u v f) := by
  unfold quad mean tilt bend corner
  simp only [hf.left true true,hf.left true false,hf.left false true,
    hf.right true true,hf.right true false,hf.right false true]
  field_simp
  ring

lemma boundary_choice (hf : Good f) (hx : 0<x) (hy : 0<y) (hu : 0<u) (hv : 0<v)
    (ha : a∈Set.Ioo (0:ℝ) 1) (hb : 1<b) :
    quad x y u v f ≤ quad (x*a) (y*a) (u/a) (v/a) f ∨
    quad x y u v f ≤ quad (x*b) (y*b) (u/b) (v/b) f := by
  by_contra! h
  have h0 := zero_lt_one.trans hb
  have hl := mul_neg_of_pos_of_neg ha.1 (sub_neg.mpr h.1)
  have hr := mul_neg_of_pos_of_neg h0 (sub_neg.mpr h.2)
  rw [expand hf ha.1] at hl
  rw [expand hf h0] at hr
  have hd : 0≤bend x y u v f := mul_nonneg (mul_pos hu hv).le (add_nonneg
    (mul_nonneg hx.le hf.side₁) (mul_nonneg hy.le hf.side₂))
  have h1 : bend x y u v f<a*tilt x y u v f := by
    by_contra! hn
    exact hl.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.2.le) (sub_nonpos.mpr hn))
  have ht := pos_of_mul_pos_right (hd.trans_lt h1) ha.1.le
  have hh := h1.trans (mul_lt_mul_of_pos_right (ha.2.trans hb) ht)
  exact hr.not_ge (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hh)).le

def Boundary (X Y U V : ℝ) :=
  X∈Set.Ioc (0:ℝ) 1 ∧ Y∈Set.Ioc (0:ℝ) 1 ∧ U∈Set.Ioc (0:ℝ) 1 ∧ V∈Set.Ioc (0:ℝ) 1 ∧
    (X=1 ∨ Y=1 ∨ U=1 ∨ V=1)

theorem remove (hf : Good f) (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hu : u∈Set.Ioo (0:ℝ) 1) (hv : v∈Set.Ioo (0:ℝ) 1) :
    ∃ X Y U V : ℝ, Boundary X Y U V ∧ X*Y*U*V=x*y*u*v ∧
      quad x y u v f≤quad X Y U V f := by
  let a := max u v
  let b := 1/max x y
  have ha : a∈Set.Ioo (0:ℝ) 1 := ⟨hu.1.trans_le (le_max_left _ _),max_lt hu.2 hv.2⟩
  have hm : 0<max x y := hx.1.trans_le (le_max_left _ _)
  have hb : 1<b := (one_lt_div hm).mpr (max_lt hx.2 hy.2)
  have hb0 := zero_lt_one.trans hb
  rcases boundary_choice hf hx.1 hy.1 hu.1 hv.1 ha hb with h|h
  · refine ⟨_,_,_,_,?_,?_,h⟩
    · refine ⟨⟨mul_pos hx.1 ha.1,mul_le_one₀ hx.2.le ha.1.le ha.2.le⟩,
        ⟨mul_pos hy.1 ha.1,mul_le_one₀ hy.2.le ha.1.le ha.2.le⟩,
        ⟨div_pos hu.1 ha.1,(div_le_one ha.1).mpr (le_max_left _ _)⟩,
        ⟨div_pos hv.1 ha.1,(div_le_one ha.1).mpr (le_max_right _ _)⟩,?_⟩
      rcases le_total u v with he|he
      · right;right;right;rw [show a=v from max_eq_right he,div_self hv.1.ne']
      right;right;left;rw [show a=u from max_eq_left he,div_self hu.1.ne']
    have ht := ha.1
    field_simp
  refine ⟨_,_,_,_,?_,?_,h⟩
  · have he : max x y*b=1 := mul_div_cancel₀ _ hm.ne'
    refine ⟨⟨mul_pos hx.1 hb0,(mul_le_mul_of_nonneg_right (le_max_left _ _) hb0.le).trans_eq he⟩,
      ⟨mul_pos hy.1 hb0,(mul_le_mul_of_nonneg_right (le_max_right _ _) hb0.le).trans_eq he⟩,
      ⟨div_pos hu.1 hb0,(div_le_one hb0).mpr (hu.2.trans hb).le⟩,
      ⟨div_pos hv.1 hb0,(div_le_one hb0).mpr (hv.2.trans hb).le⟩,?_⟩
    rcases le_total x y with h|h
    · right;left; rwa [max_eq_right h] at he
    left;rwa [max_eq_left h] at he
  field_simp

lemma all_four (f : Four) (h : ∀ i j k l, (i=false ∨ j=false ∨ k=false ∨ l=false) →
    f i j k l=0) (x y u v : ℝ) :
    quad x y u v f=x*y*u*v*f true true true true := by
  unfold quad mean
  simp [h]
  ring

end
end SharedDice.Alternating
