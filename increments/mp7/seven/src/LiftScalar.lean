import LiftPoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
open Tilt
noncomputable section
variable {x y a b D L v q : ℝ}

structure Sep (x y a b : ℝ) : Prop where
  hx : x ∈ Set.Icc (0:ℝ) a
  hy : y ∈ Set.Icc (0:ℝ) b
  ha : a ≤ 1
  hb : b ≤ 1
  sep : x+y ≤ a+b-a*b
  strong : cap*(a*b) < (x*y)^2

namespace Sep
lemma pos (h : Sep x y a b) : 0 < x*y := by
  have ht := (mul_nonneg cap_pos.le
    (mul_nonneg (h.hx.1.trans h.hx.2) (h.hy.1.trans h.hy.2))).trans_lt h.strong
  exact (mul_nonneg h.hx.1 h.hy.1).lt_of_ne (by intro he;rw [←he] at ht;norm_num at ht)

lemma union (h : Sep x y a b) : x+y ≤ 1 := by
  linarith only [h.sep,mul_nonneg (sub_nonneg.mpr h.ha) (sub_nonneg.mpr h.hb)]

lemma refined (h : Sep x y a b) : x*y+(a-x)*(b-x) ≤ a*b*(1-x) := by
  linarith only [mul_le_mul_of_nonneg_left h.sep h.hx.1]

lemma cubic (h : Sep x y a b) (hl : x ≤ y) : cap < x*y*(1-x) := by
  have he : x*y ≤ a*b*(1-x) := by
    linarith only [h.refined,mul_nonneg (sub_nonneg.mpr h.hx.2) (sub_nonneg.mpr (hl.trans h.hy.2))]
  have hp := h.pos
  have hab := hp.trans_le (mul_le_mul h.hx.2 h.hy.2 h.hy.1 (h.hx.1.trans h.hx.2))
  apply lt_of_mul_lt_mul_right _ hab.le
  linarith only [h.strong,mul_le_mul_of_nonneg_left he hp.le]

lemma high (h : Sep x y a b) (hl : x ≤ y) : 4*cap < y := by
  linarith only [h.cubic hl,mul_nonneg h.hy.1 (sq_nonneg (2*x-1))]

lemma small (h : Sep x y a b) (hl : x ≤ y) : x < 1/2 := by
  linarith only [h.union,h.high hl,cap_eighth]

lemma discount_bound (h : Sep x y a b) (hl : x ≤ y) :
    2*(1-x)*(1-x-y) ≤ 1/8 := by
  have hp := poly_discount h.hx.1 (h.small hl)
  unfold poly at hp
  apply le_of_mul_le_mul_left _ (pos_of_mul_pos_left h.pos h.hy.1)
  linarith only [hp,h.cubic hl]

lemma gap (h : Sep x y a b) (hl : x ≤ y) : a-x ≤ 2/5*(1-x) := by
  have h0 := h.hx.1
  have h1 := sub_nonneg.mpr (h.hx.2.trans h.ha)
  have h2 : y ≤ 1-x := by linarith only [h.union]
  have h3 : cap*((a-x)*(b-x)) ≤ x*y*(x*y*(1-x)-cap) := by
    linarith only [mul_le_mul_of_nonneg_right h.strong.le h1,
      mul_le_mul_of_nonneg_left h.refined cap_pos.le]
  have h4 := poly_gap h0 (h.small hl)
  have h5 := mul_le_mul_of_nonneg_left h2 h0
  have h6 : x*y*(1-x)-cap ≤ poly x-cap := by
    unfold poly; linarith only [mul_le_mul_of_nonneg_right h5 h1]
  have h7 := mul_le_mul h5 h6 (sub_nonneg.mpr (h.cubic hl).le) (mul_nonneg h0 h1)
  have h8 : 4*cap-x ≤ b-x := by linarith only [h.high hl,h.hy.2]
  apply le_of_mul_le_mul_left _ (show 0 < cap*(4*cap-x) from
    mul_pos cap_pos (by linarith only [h.small hl,cap_eighth]))
  linarith only [h3,h7,mul_le_mul_of_nonneg_right h4 h1,
    mul_le_mul_of_nonneg_left h8 (mul_nonneg cap_pos.le (sub_nonneg.mpr h.hx.2))]

lemma neg_bound (h : Sep x y a b) (hl : x ≤ y) : y^2 ≤ (1-x)^2*b := by
  have hb := h.hy.1.trans h.hy.2
  have h1 : 2/3 ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    linarith only [h.high hl,h.hy.2,cap_eighth]
  have h2 := Real.sqrt_le_sqrt h.hb
  rw [Real.sqrt_one] at h2
  have h3 : 0 ≤ 1-x := sub_nonneg.mpr (h.hx.2.trans h.ha)
  have he := Real.sq_sqrt hb
  have h4 : y ≤ (1-x)*Real.sqrt b := by
    have hg : (1+Real.sqrt b)*(a-x) ≤ (1-x)*Real.sqrt b := by
      linarith only [mul_le_mul_of_nonneg_left (h.gap hl)
        (show 0 ≤ 1+Real.sqrt b by positivity),mul_le_mul_of_nonneg_left h1 h3]
    linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h2),h.sep,
      congrArg (fun z : ℝ => z*(1-a)) he]
  simpa only [mul_pow,he] using pow_le_pow_left₀ h.hy.1 h4 2

lemma gain (h : Sep x y a b) (hl : x ≤ y) (hL : a*L=x^2)
    (hD : b*D=y^2) (hstrong : cap < L*D) :
    L*D ≤ cap*(1+discount (L*D)*F a) := by
  have hx := pos_of_mul_pos_left h.pos h.hy.1
  have ha := hx.trans_le h.hx.2
  have hb := (pos_of_mul_pos_right h.pos h.hx.1).trans_le h.hy.2
  have hd : D ≤ (1-x)^2 := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [h.neg_bound hl,hD]
  have h1 : a*(L*D) ≤ (x*(1-x))^2 := by
    rw [← mul_assoc,hL,mul_pow]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg x)
  have hu : a < 1/2 := by
    have hu' : (x*(1-x))^2 ≤ (1/4:ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg hx.le (sub_nonneg.mpr (h.hx.2.trans h.ha)))
        (by linarith only [sq_nonneg (2*x-1)]) 2
    linarith only [h1,hu',mul_lt_mul_of_pos_left hstrong ha,mul_lt_mul_of_pos_left cap_eighth ha]
  apply amplify_new ha.le hu hstrong
  apply le_of_mul_le_mul_left _ ha
  have h0 : x*(1-x) ≤ a*(1-a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h.hx.2)
      (show 0 ≤ 1-a-x by linarith only [hu,h.hx.2])]
  unfold poly
  linarith only [h1,pow_le_pow_left₀
    (mul_nonneg hx.le (sub_nonneg.mpr (h.hx.2.trans h.ha))) h0 2]

end Sep
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
