import Critical

/-! Dual certificates for the one-coordinate subgames and for the reduced triangle game. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
open Rigidity
variable {n : ℕ}
noncomputable section

def bid (p : Die n → I) (t : Table n) (w : ℝ) : ℝ :=
  linear (headPoly p t) (tailPoly p t) w

lemma bid_line (p : Die n → I) (d : Die n) (t : Table n) (w : ℝ) :
    bid p t w = (1-(p d:ℝ))*bid (pin p d false) t w +
      (p d:ℝ)*bid (pin p d true) t w :=
  avg_linear p d (fun z => ∏ i, (t i (fun e => z e.val) : ℝ))
    (fun z => ∏ i, (1-(t i (fun e => z e.val) : ℝ))) w

lemma bid_change (p : Die n → I) (d : Die n) (t : Table n) (w : ℝ) (r : I) :
    bid (Function.update p d r) t w = (1-(r:ℝ))*bid (pin p d false) t w +
      (r:ℝ)*bid (pin p d true) t w := by
  rw [bid_line (Function.update p d r) d]
  simp only [Function.update_self,pin,Function.update_idem]

theorem unique_dual {p : Die n → I} {t : Table n} {v : ℝ} (h : StationaryAt p t v) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, (∀ r : ℝ, bid p t r = v) ∧
      ∀ d ∈ live p, (∀ u : I, bid (Function.update p d u) t w = v) ∧
        ∀ r : ℝ, r ≠ w → ∃ b, v < bid (pin p d b) t r := by
  obtain ⟨_,_,hH,hT,hmin,w,hw,haxis⟩ := h
  have hcur (r : ℝ) : bid p t r = v := by
    unfold bid linear
    rw [hH,hT]
    ring
  refine ⟨w,hw,hcur,fun d hd => ⟨?_,?_⟩⟩
  · intro u
    rw [bid_change,show bid (pin p d false) t w = v from haxis d hd false,
      show bid (pin p d true) t w = v from haxis d hd true]
    ring
  · intro r hr
    by_contra! hbad
    have hcur' := (hcur r).ge
    rw [bid_line p d] at hcur'
    have h0 := (two_bounds (mem_live.mp hd).1 (mem_live.mp hd).2
      (hbad false) (hbad true) hcur').1
    have h1 := haxis d hd false
    let x := headPoly (pin p d false) t
    let y := tailPoly (pin p d false) t
    change linear x y r = v at h0
    change linear x y w = v at h1
    unfold linear at h0 h1
    have he : (r-w)*(x-y) = 0 := by linarith only [h0,h1]
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hr))
    have hh : min x y < v := hmin d hd false
    rw [he',min_self] at hh
    rw [he'] at h0
    linarith only [hh,h0]

#print axioms unique_dual

/-- Conditional success scores after fixing the common die of the two
deviators from the triangle and letting u and v be their two response rates. -/
def triH (m : ℕ) (x p u v : ℝ) := x^2 * p^m * u*v
def triT (m : ℕ) (x p u v : ℝ) := (1-p)^m*(1-x^2-x*(1-x)*(u+v))

lemma tri_balance {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore m x (pairBias x) = tailScore m x (pairBias x)) :
    (1-pairBias x)^(m+1)*(1-x^2) = headScore m x (pairBias x) ∧
    pairBias x*x^2*pairBias x^m = 2*(1-pairBias x)^(m+1)*x*(1-x) := by
  let p := pairBias x
  have h0 := hx.1
  have rel : p*(1+x)=2*x^2 := by
    unfold p pairBias
    exact div_mul_cancel₀ _ (by positivity)
  have he : (1-p)^(m+1)*(1-x^2) = headScore m x p := by
    change headScore m x p = tailScore m x p at hb
    rw [hb,pow_succ]
    unfold tailScore
    linear_combination -(1-p)^m*(1-x)*rel
  refine ⟨he,?_⟩
  change p*x^2*p^m = 2*(1-p)^(m+1)*x*(1-x)
  apply mul_left_cancel₀ h0.ne'
  unfold headScore at he
  linear_combination -p*he + (1-p)^(m+1)*(1-x)*rel

theorem tri_dual_identity {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore m x (pairBias x) = tailScore m x (pairBias x)) (u v : ℝ) :
    linear (triH m x (pairBias x) u v) (triT m x (pairBias x) u v) (pairBias x) =
      headScore m x (pairBias x) -
        (1-pairBias x)^(m+1)*x*(1-x)*(u*(1-v)+v*(1-u)) := by
  obtain ⟨he,hk⟩ := tri_balance hx hb
  unfold linear triH triT
  rw [pow_succ] at he hk ⊢
  linear_combination he + u*v*hk

theorem tri_dual_bound {m : ℕ} {x u v : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore m x (pairBias x) = tailScore m x (pairBias x))
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    linear (triH m x (pairBias x) u v) (triT m x (pairBias x) u v) (pairBias x) ≤
      headScore m x (pairBias x) := by
  rw [tri_dual_identity hx hb]
  have hk := sub_pos.mpr (bias_range hx).2
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hs := add_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hv.2))
    (mul_nonneg hv.1 (sub_nonneg.mpr hu.2))
  exact sub_le_self _ (by positivity)

theorem tri_minimax {m : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hb : headScore m x (pairBias x) = tailScore m x (pairBias x)) (r : ℝ) :
    max (linear (triH m x (pairBias x) 0 0) (triT m x (pairBias x) 0 0) r)
        (linear (triH m x (pairBias x) 1 1) (triT m x (pairBias x) 1 1) r) ≥
      headScore m x (pairBias x) := by
  let P := fun a => linear (triH m x (pairBias x) a a) (triT m x (pairBias x) a a) r
  have mixh : x * triH m x (pairBias x) 1 1 + (1-x)*triH m x (pairBias x) 0 0 =
      headScore m x (pairBias x) := by unfold triH headScore; ring
  have mixt : x * triT m x (pairBias x) 1 1 + (1-x)*triT m x (pairBias x) 0 0 =
      headScore m x (pairBias x) := by rw [hb]; unfold triT tailScore; ring
  have hm : x * P 1 + (1-x)*P 0 = headScore m x (pairBias x) := by
    unfold P linear
    linear_combination r*mixh + (1-r)*mixt
  change max (P 0) (P 1) ≥ _
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (P 0) (P 1)) hx.1.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (P 0) (P 1)) (sub_nonneg.mpr hx.2.le)
  linarith only [hm,h1,h2]

#print axioms tri_dual_identity
#print axioms tri_dual_bound
#print axioms tri_minimax

end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Optimality
