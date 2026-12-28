import Path

/-! Univariate bounds for the two possible endpoint estimates. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
noncomputable section

def G (k : Bool) : ℝ := if k then 4/9 else 121/225
def L (k : Bool) : ℝ := if k then 1 else 841/900
def peak (z : ℝ) := 64*z*(19-4*z)/729
def discriminant (k : Bool) (z : ℝ) :=
  64/27 * (L k*peak z*(1+z)^4 - 16*G k*z^2) - (L k*peak z)^2 * (1+z)^4

lemma Gpos (k : Bool) : 0 ≤ G k := by cases k <;> norm_num [G]
lemma Lpos (k : Bool) : 0 ≤ L k := by cases k <;> norm_num [L]

lemma discr_left (k : Bool) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ discriminant k ((11/8 + 35/16*u)/(1+u)) := by
  cases k <;> unfold discriminant peak G L <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> ring_nf <;> positivity

lemma discr_right (k : Bool) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ discriminant k ((35/16 + 3*u)/(1+u)) := by
  cases k <;> unfold discriminant peak G L <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> ring_nf <;> positivity

lemma rescale {x a b : ℝ} (h1 : a ≤ x) (h2 : x < b) :
    ∃ u : ℝ, 0 ≤ u ∧ x = (a+b*u)/(1+u) := by
  let u := (x-a)/(b-x)
  have h : 0 ≤ u := div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)
  refine ⟨u,h,?_⟩
  rw [eq_div_iff (by positivity : 1+u ≠ 0)]
  have he : u*(b-x)=x-a := div_mul_cancel₀ _ (sub_pos.mpr h2).ne'
  linarith only [he]

lemma discr_middle (k : Bool) {z : ℝ} (hz : 11/8 ≤ z) (hz' : z < 3) :
    0 ≤ discriminant k z := by
  rcases lt_or_ge z (35/16) with h|h
  · obtain ⟨u,hu,hz0⟩ := rescale hz h
    rw [hz0];exact discr_left k hu
  · obtain ⟨u,hu,hz0⟩ := rescale h hz'
    rw [hz0];exact discr_right k hu

lemma quad {A B m : ℝ} (h : B^2 ≤ 64/27 * (B-A)) :
    A*m^2 + B*m*(1-m) ≤ 16/27 := by
  linarith only [sq_nonneg (B*m-32/27),mul_le_mul_of_nonneg_right h (sq_nonneg m)]

lemma regions (k : Bool) {z m : ℝ} (hz : 0 ≤ z) (hm : m ∈ Set.Icc (0:ℝ) 1)
    {C : ℝ} (hlo : C ≤ 4*z/(2+z)) (hhi : 11/8 ≤ z → C ≤ peak z) :
    (16*G k*z^2/(1+z)^4)*m^2 + (L k*C)*m*(1-m) ≤ 16/27 := by
  have step (A B : ℝ) (ha : 16*G k*z^2/(1+z)^4 ≤ A) (hb : C ≤ B)
      (hd : (L k*B)^2 ≤ 64/27 * (L k*B-A)) :
      (16*G k*z^2/(1+z)^4)*m^2 + (L k*C)*m*(1-m) ≤ 16/27 := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg m))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (Lpos k)) hm.1) (sub_nonneg.mpr hm.2))) (quad hd)
  have upper (c : ℝ) (hc : 0 ≤ c) (hc' : 4*z ≤ c*(1+z)^2) :
      16*G k*z^2/(1+z)^4 ≤ c^2 * G k := by
    rw [div_le_iff₀ (by positivity)]
    have he := pow_le_pow_left₀ (by positivity) hc' 2
    linarith only [mul_le_mul_of_nonneg_right he (Gpos k)]
  rcases lt_or_ge z (11/8) with h|h
  · refine step (1^2 * G k) (44/27) ?_ ?_ ?_
    · apply upper 1 (by norm_num)
      linarith only [sq_nonneg (z-1)]
    · exact hlo.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    · cases k <;> norm_num [G,L]
  rcases lt_or_ge z 3 with h3|h3
  · apply step _ _ le_rfl (hhi h)
    have he := discr_middle k h h3
    unfold discriminant at he
    field_simp
    linarith only [he]
  · refine step ((3/4)^2 * G k) (448/243) ?_ ?_ ?_
    · apply upper (3/4) (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 3*z-1 by linarith)]
    · refine (hhi h).trans ?_
      unfold peak
      nlinarith only [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 4*z-7 by linarith)]
    · cases k <;> norm_num [G,L]

lemma peak_est {r w : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 4/27 ≤ r*(1-r)*w) :
    let z := r/(1-r)
    let C := 16*r^2*w*(1-r*(2-r)*w)
    C ≤ 4*z/(2+z) ∧ (11/8 ≤ z → C ≤ peak z) := by
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have h2 : 0 < 2-r := by linarith
  have he : 4*(r/(1-r))/(2+r/(1-r)) = 4*r/(2-r) := by
    field_simp
    ring
  dsimp only
  rw [he]
  constructor
  · rw [le_div_iff₀ h2]
    linarith only [mul_nonneg h0.le (sq_nonneg (1-2*r*(2-r)*w))]
  · intro hz
    have hr' := (le_div_iff₀ h1).mp hz
    have hq : 0 ≤ (2-r)*(r*(1-r)*w+4/27)-(1-r) := by
      linarith only [mul_le_mul_of_nonneg_left hw h2.le,hr']
    unfold peak
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hw) hq]

theorem mix_product (k : Bool) {r w m : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 4/27 ≤ r*(1-r)*w) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    16*G k*r^2*(1-r)^2*m^2 + 16*L k*r^2*(1-r*(2-r)*w)*w*m*(1-m) ≤ 16/27 := by
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  obtain ⟨h,h'⟩ := peak_est hr hw
  have he := regions k (div_nonneg h0.le h1.le) hm h h'
  have hx : 16*G k*(r/(1-r))^2/(1+r/(1-r))^4 = 16*G k*r^2*(1-r)^2 := by
    field_simp
    ring
  rw [hx] at he
  linarith only [he]

lemma endpoint_low {p : ℝ} (h0 : 9/50 ≤ p) (h1 : p ≤ 3/10) :
    (1/6 + 5/6 * p^2)*(5/6 * (1-p)^2) ≤ 1/9 := by
  rcases h1.eq_or_lt with he|he
  · rw [he];norm_num
  obtain ⟨u,hu,h⟩ := rescale h0 he
  rw [h,← sub_nonneg]
  field_simp
  ring_nf
  positivity

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
