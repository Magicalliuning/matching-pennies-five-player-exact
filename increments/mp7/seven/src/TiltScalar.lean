import TiltPotential
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
noncomputable section
variable {x y a b D : ℝ}

structure Clash (x y a b : ℝ) : Prop where
  hx : x ∈ Set.Icc (0:ℝ) a
  hy : y ∈ Set.Icc (0:ℝ) b
  ha : a ≤ 1
  hb : b ≤ 1
  sep : x+y ≤ a+b-a*b
  strong : C*(a*b) < (x*y)^2

namespace Clash

lemma pos (h : Clash x y a b) : 0 < x*y := by
  have hn := mul_nonneg (h.hx.1.trans h.hx.2) (h.hy.1.trans h.hy.2)
  have ht := (mul_nonneg cpos.le hn).trans_lt h.strong
  exact (mul_nonneg h.hx.1 h.hy.1).lt_of_ne (by intro he;rw [← he] at ht;norm_num at ht)

lemma union (h : Clash x y a b) : x+y ≤ 1 := by
  linarith only [h.sep,mul_nonneg (sub_nonneg.mpr h.ha) (sub_nonneg.mpr h.hb)]

lemma refined (h : Clash x y a b) :
    x*y+(a-x)*(b-x) ≤ a*b*(1-x) := by
  linarith only [mul_le_mul_of_nonneg_left h.sep h.hx.1]

lemma cubic (h : Clash x y a b) (hl : x ≤ y) : C < x*y*(1-x) := by
  have he : x*y ≤ a*b*(1-x) := by
    linarith only [h.refined,mul_nonneg (sub_nonneg.mpr h.hx.2) (sub_nonneg.mpr (hl.trans h.hy.2))]
  have hp := h.pos
  have hab := hp.trans_le (mul_le_mul h.hx.2 h.hy.2 h.hy.1 (h.hx.1.trans h.hx.2))
  apply lt_of_mul_lt_mul_right _ hab.le
  linarith only [h.strong,mul_le_mul_of_nonneg_left he hp.le]

lemma big (h : Clash x y a b) (hl : x ≤ y) : 9/16 < y := by
  have he := h.cubic hl
  unfold C at he
  linarith only [he,mul_nonneg h.hy.1 (sq_nonneg (2*x-1))]

lemma bounds (h : Clash x y a b) (hl : x ≤ y) :
    1/4 < x ∧ x < 17/40 ∧ 1-x-y < 1/20 := by
  have hz := h.cubic hl
  have hu := h.union
  have h1 : 0 < x := pos_of_mul_pos_left h.pos h.hy.1
  have h2 := h.big hl
  have h3 : C < x*(1-x)^2 := by
    linarith only [hz,mul_nonneg (mul_nonneg h1.le (sub_nonneg.mpr (h.hx.2.trans h.ha)))
      (show 0 ≤ 1-x-y by linarith)]
  unfold C at hz h3
  have h4 : 1/4 < x := by
    by_contra! hn
    have hp : 0 ≤ 16*x^2-28*x+9 := by linarith only [hn,sq_nonneg x]
    linarith only [h3,mul_nonneg (show 0 ≤ 1-4*x by linarith) hp]
  have h5 : x < 17/40 := by
    by_contra! hn
    have hp : 16*x^2-28*x+9 ≤ 0 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ 28-16*(x+17/40) by linarith only [hl,hu])]
    linarith only [h3,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*x-1 by linarith) hp]
  refine ⟨h4,h5,?_⟩
  have hm : 3/16 ≤ x*(1-x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h4.le) (show 0 ≤ 3/4-x by linarith)]
  have hcap : x*(1-x)^2 ≤ 4/27 := by
    linarith only [mul_nonneg (sq_nonneg (3*x-1)) (show 0 ≤ 4-3*x by linarith)]
  by_contra! hn
  linarith only [hz,hcap,mul_le_mul hm hn (by norm_num) ((by norm_num : (0:ℝ)≤3/16).trans hm)]

lemma small_gap (h : Clash x y a b) (hl : x ≤ y) : a-x ≤ (1-x)/4 := by
  have h1 := h.big hl
  have h2 := (h.bounds hl).2.1
  have h3 := h.cubic hl
  have h4 : x*y*(1-x) ≤ 4/27 := by
    linarith only [mul_nonneg (mul_nonneg h.hx.1 (sub_nonneg.mpr (h.hx.2.trans h.ha)))
        (show 0 ≤ 1-x-y by linarith only [h.union]),
      mul_nonneg (sq_nonneg (3*x-1)) (show 0 ≤ 4-3*x by linarith)]
  have h5 : x*y ≤ 1/4 := by
    nlinarith only [sq_nonneg (x-y),pow_le_pow_left₀ (add_nonneg h.hx.1 h.hy.1) h.union 2]
  have hg := h.strong
  unfold C at hg
  have h6 : 9/64*((a-x)*(b-x)) ≤ 1/4*(4/27-9/64) := by
    linarith only [mul_le_mul_of_nonneg_left h4 h.pos.le,
      mul_le_mul_of_nonneg_right hg.le (sub_nonneg.mpr (h.hx.2.trans h.ha)),
      h.refined,mul_le_mul_of_nonneg_right h5 (show 0 ≤ (4/27:ℝ)-9/64 by norm_num)]
  have h7 : 1/8 ≤ b-x := by linarith only [h1,h2,h.hy.2]
  linarith only [h6,h2,mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr h.hx.2)]

lemma neg_bound (h : Clash x y a b) (hl : x ≤ y) : y^2 ≤ (1-x)^2*b := by
  have hb := h.hy.1.trans h.hy.2
  have h1 : 1/2 ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    linarith only [h.big hl,h.hy.2]
  have h2 := Real.sqrt_le_sqrt h.hb
  rw [Real.sqrt_one] at h2
  have h3 : 0 ≤ 1-x := sub_nonneg.mpr (h.hx.2.trans h.ha)
  have he := Real.sq_sqrt hb
  have h4 : y ≤ (1-x)*Real.sqrt b := by
    have hg : (1+Real.sqrt b)*(a-x) ≤ (1-x)*Real.sqrt b := by
      linarith only [mul_le_mul_of_nonneg_left (h.small_gap hl)
        (show 0 ≤ 1+Real.sqrt b by positivity),
        mul_le_mul_of_nonneg_left h1 h3,h3]
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h2),h.sep,
      congrArg (fun z : ℝ => z*(1-a)) he]
  simpa only [mul_pow,he] using pow_le_pow_left₀ h.hy.1 h4 2

end Clash

def adj (D v q : ℝ) := q * min 1 (max (v/D) (q/Real.sqrt D))

lemma adj_range {v q : ℝ} (hv : 0 ≤ v) (hq : q ∈ Set.Icc (0:ℝ) 1) (hD : 0 ≤ D) :
    adj D v q ∈ Set.Icc (0:ℝ) q := by
  unfold adj
  have h0 := hq.1
  exact ⟨mul_nonneg h0 (le_min zero_le_one (le_max_of_le_left (div_nonneg hv hD))),
    mul_le_of_le_one_right h0 (min_le_left _ _)⟩

lemma adj_lift {u v q t : ℝ} (hu : 1/4 < u) (hu' : u < 17/40)
    (hD : 0 < D) (hD' : D ≤ (1-u)^2)
    (ht : 1 < t) (he : t*C = D*u)
    (h0 : 0 ≤ q) (hq : q ≤ 1) (hv0 : v ≤ q) (hv : u*v ≤ C)
    (hgap : q ≤ v + 1/20) :
    (1-q)*(1+growth t * F (1-q)) ≤ 1-adj D v q := by
  have h1 : 0 < u := by linarith
  have h2 : 0 < t := by linarith
  have hx : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one h2).mpr ht.le)
  have hx' : 1-1/t ≤ 1 := sub_le_self _ (by positivity)
  have hg : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have h3 : v/D ≤ 1/t := by
    rw [div_le_div_iff₀ hD h2]
    apply le_of_mul_le_mul_left _ h1
    linarith only [he,mul_le_mul_of_nonneg_right hv h2.le]
  have hs := Real.sqrt_le_iff.mpr ⟨show 0 ≤ 1-u by linarith,hD'⟩
  have h4 : q/Real.sqrt D ≤ 1/t := by
    have h6 : u*(Real.sqrt D*q) ≤ C := by
      have h7 := mul_le_mul_of_nonneg_right hs h0
      have h8 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1-u by linarith)
      unfold C at *
      linarith only [mul_le_mul_of_nonneg_left (h7.trans h8) h1.le,
        mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-u by linarith),
        sq_nonneg u,h1]
    rw [div_le_div_iff₀ hg h2]
    apply le_of_mul_le_mul_left _ (mul_pos h1 hg)
    linarith only [he,mul_le_mul_of_nonneg_right h6 h2.le,
      congrArg (fun z : ℝ => u*z) (Real.sq_sqrt hD.le)]
  have h5 : min 1 (max (v/D) (q/Real.sqrt D)) ≤ 1/t :=
    (min_le_right _ _).trans (max_le h3 h4)
  have h6 : min 1 (max (v/D) (q/Real.sqrt D)) ≤ q/D := by
    apply le_trans (min_le_right _ _)
    apply max_le
    · exact div_le_div_of_nonneg_right hv0 hD.le
    · apply div_le_div_of_nonneg_left h0 hD
      nlinarith only [Real.sq_sqrt hD.le,mul_nonneg hg.le
        (show 0 ≤ 1-Real.sqrt D by linarith)]
  have h7 : 8/25 ≤ D/t := by
    rw [le_div_iff₀ h2]
    apply le_of_mul_le_mul_right _ h1
    unfold C at he
    linarith only [he,mul_le_mul_of_nonneg_left hu'.le h2.le,h2]
  have h8 : 119/200*(1-1/t)*(1+(1-q)) ≤ 1-min 1 (max (v/D) (q/Real.sqrt D)) := by
    rcases le_total (8/25) q with h|h
    · linarith only [h5,mul_le_mul_of_nonneg_left h hx,hx]
    · have h9 : 1/t - q/D ≥ 8/25-q := by
        apply le_of_mul_le_mul_right _ hD
        rw [sub_mul (1/t) (q/D),div_mul_cancel₀ _ hD.ne',div_mul_eq_mul_div,one_mul]
        linarith only [h7,mul_le_mul_of_nonneg_left (show D ≤ 1 by nlinarith)
          (sub_nonneg.mpr h)]
      linarith only [h6,h9,hx,h,mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h)]
  have h9 := F_frac (x:=1-q) ⟨by linarith,by linarith⟩
  unfold adj growth
  linarith only [mul_le_mul_of_nonneg_right h8 h0,mul_le_mul_of_nonneg_left h9 hx]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
