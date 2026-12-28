import Global

/-! A polynomial replacement for the logarithm of the amplification of
a product measure. Only the interval [1/4,17/40] is needed below. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def C : ℝ := 9/64
lemma cpos : 0 < C := by norm_num [C]
def R (x : ℝ) := (1-x)/(1+x)
def F (x : ℝ) := 2*R x + 2/3*(R x)^3

lemma F_nn {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ F x := by
  have h0 := hx.1
  have he : 0 ≤ R x := div_nonneg (sub_nonneg.mpr hx.2) (by positivity)
  unfold F
  positivity

lemma F_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    F (x*y) ≤ F x + F y := by
  have h0 := hx.1
  have h1 := hy.1
  have ha : 0 ≤ R x := div_nonneg (sub_nonneg.mpr hx.2) (by positivity)
  have hb : 0 ≤ R y := div_nonneg (sub_nonneg.mpr hy.2) (by positivity)
  have he : R (x*y) = (R x+R y)/(1+R x*R y) := by
    rw [eq_div_iff (by positivity)]
    unfold R
    field_simp
    ring
  unfold F
  rw [he]
  generalize R x = a at ha ⊢
  generalize R y = b at hb ⊢
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma F_frac {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    2*x*F x ≤ (1-x)*(1+x) := by
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  unfold F R
  field_simp
  linarith only [mul_nonneg (pow_nonneg h1 3) (show 0 ≤ 3*x^2 + 2*x + 3 by positivity)]

lemma F_simple {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x * F x ≤ 1-x := by
  nlinarith only [F_frac hx,sq_nonneg (1-x)]

lemma F_range {x : ℝ} (hx : 1/4 ≤ x) (hx' : x ≤ 17/40) :
    x*(1-x)^2 ≤ 119/100*C*F x := by
  rcases hx'.eq_or_lt with he|he
  · rw [he];norm_num [C,F,R]
  obtain ⟨u,hu,h⟩ := Wedge.rescale hx he
  rw [h,← sub_nonneg]
  unfold C F R
  field_simp
  ring_nf
  positivity

lemma F_shift {a u : ℝ} (hu : 0 < u) (h : u ≤ a) (ha : a ≤ 1) :
    u*F u ≤ a*F a + (a-u) := by
  have h0 := hu.trans_le h
  have hv : u/a ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one h0).mpr h⟩
  have he := F_mul hv ⟨h0.le,ha⟩
  rw [div_mul_cancel₀ _ h0.ne'] at he
  have hg := mul_le_mul_of_nonneg_left (F_simple hv) h0.le
  rw [← mul_assoc,mul_div_cancel₀ _ h0.ne',mul_sub,mul_one,mul_div_cancel₀ _ h0.ne'] at hg
  linarith only [mul_le_mul_of_nonneg_left he hu.le,hg,
    mul_le_mul_of_nonneg_right h (F_nn ⟨h0.le,ha⟩)]

def growth (t : ℝ) := 119/100*(1-1/t)

lemma amplify {u a t : ℝ} (h0 : 1/4 ≤ u) (h1 : u ≤ 17/40)
    (hu : u ≤ a) (ha : a ≤ 1) (ht : 1 ≤ t) (ht' : t*C ≤ u*(1-u)^2) :
    u*t ≤ a*(1+growth t*F a) := by
  have h2 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ 256/243 := by
    unfold C at ht'
    linarith only [ht',mul_nonneg (sq_nonneg (3*u-1)) (show 0 ≤ 4-3*u by linarith)]
  have hg : 0 ≤ growth t := mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((div_le_one ht0).mpr ht))
  have hg' : growth t ≤ 1 := by unfold growth;field_simp;linarith
  have hr : t ≤ 119/100*F u := by
    apply le_of_mul_le_mul_left _ cpos
    linarith only [ht',F_range h0 h1]
  have hs : t-1 ≤ growth t*F u := by
    have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ t-1 by linarith)
    unfold growth
    field_simp
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hs h2.le,
    mul_le_mul_of_nonneg_left (F_shift h2 hu ha) hg,
    mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hu)]

lemma gain_prod {α : Type} (S : Finset α) (g h : α → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hp : ∀ i ∈ S, g i ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i ∈ S, g i*(1+u*F (g i)) ≤ h i) :
    (∏ i ∈ S, g i)*(1+u*F (∏ i ∈ S, g i)) ≤ ∏ i ∈ S, h i := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [F,R]
  | @insert i S hi ih =>
    have hh := hp i (Finset.mem_insert_self _ _)
    have hS := fun j (hj : j ∈ S) => hp j (Finset.mem_insert_of_mem hj)
    have hw := ih hS (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hq := hb i (Finset.mem_insert_self _ _)
    have hr : (∏ j ∈ S,g j) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg (fun j hj => (hS j hj).1),
        Finset.prod_le_one (fun j hj => (hS j hj).1) (fun j hj => (hS j hj).2)⟩
    have h1 := F_nn hh
    have h2 := F_nn hr
    have hz : 0 ≤ h i := (mul_nonneg hh.1 (by positivity)).trans hq
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul hq hw (mul_nonneg hr.1 (by positivity)) hz)
    rw [mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hh.1 hr.1)
    linarith only [mul_le_mul_of_nonneg_left (F_mul hh hr) hu,
      mul_nonneg (sq_nonneg u) (mul_nonneg h1 h2)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
