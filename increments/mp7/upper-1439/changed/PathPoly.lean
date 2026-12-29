import CoreBound

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Narrow
noncomputable section
def g (k : Bool) : ℝ := if k then 1/4 else 9/16
def l (k : Bool) : ℝ := if k then 1 else 7/8
def top (z : ℝ) := z*(6-z)/4
def disc (k : Bool) (z : ℝ) :=
  601/250 * (l k*top z*(1+z)^4 - 16*g k*z^2) - (l k*top z)^2*(1+z)^4
def discLo (k : Bool) (z : ℝ) :=
  601/250*(l k*4*z*(2+z)*(1+z)^4 - 16*g k*z^2*(2+z)^2) -
    (l k*4*z)^2*(1+z)^4

lemma gpos (k : Bool) : 0 ≤ g k := by cases k <;> norm_num [g]
lemma lpos (k : Bool) : 0 ≤ l k := by cases k <;> norm_num [l]

lemma across (k : Bool) {z : ℝ} (h : 2 ≤ z) (h' : z < 4) : 0 ≤ disc k z := by
  rcases lt_or_ge z (5/2) with h1|h1
  · obtain ⟨u,hu,h0⟩ := rescale h h1
    rw [h0];cases k <;> unfold disc top g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      field_simp <;> ring_nf <;> positivity
  rcases lt_or_ge z (11/4) with h2|h2
  · obtain ⟨u,hu,h0⟩ := rescale h1 h2
    rw [h0];cases k <;> unfold disc top g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      field_simp <;> ring_nf <;> positivity
  rcases lt_or_ge z (29/10) with h3|h3
  · obtain ⟨u,hu,h0⟩ := rescale h2 h3
    rw [h0];cases k <;> unfold disc top g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      field_simp <;> ring_nf <;> positivity
  rcases lt_or_ge z (3) with he|he
  · obtain ⟨u,hu,h0⟩ := rescale h3 he
    rw [h0];cases k <;> unfold disc top g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      field_simp <;> ring_nf <;> positivity
  obtain ⟨u,hu,h0⟩ := rescale he h'
  rw [h0];cases k <;> unfold disc top g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> ring_nf <;> positivity

lemma below (k : Bool) {z : ℝ} (h : 1 ≤ z) (h' : z < 2) : 0 ≤ discLo k z := by
  obtain ⟨u,hu,h0⟩ := rescale h h'
  rw [h0];cases k <;> unfold discLo g l <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> ring_nf <;> positivity

lemma quad {A B m : ℝ} (h : B^2 ≤ 601/250*(B-A)) :
    A*m^2+B*m*(1-m) ≤ 601/1000 := by
  linarith only [sq_nonneg (B*m-601/500),mul_le_mul_of_nonneg_right h (sq_nonneg m)]

lemma regions (k : Bool) {z m : ℝ} (hz : 0 ≤ z) (hm : m ∈ Set.Icc (0:ℝ) 1)
    {C : ℝ} (hlo : C ≤ 4*z/(2+z)) (hhi : 2 ≤ z → C ≤ top z) :
    (16*g k*z^2/(1+z)^4)*m^2 + (l k*C)*m*(1-m) ≤ 601/1000 := by
  have reduce (A B : ℝ) (ha : 16*g k*z^2/(1+z)^4 ≤ A) (hb : C ≤ B)
      (hd : A*m^2+(l k*B)*m*(1-m) ≤ 601/1000) :
      (16*g k*z^2/(1+z)^4)*m^2+(l k*C)*m*(1-m) ≤ 601/1000 :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg m))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (lpos k)) hm.1) (sub_nonneg.mpr hm.2))) hd
  have upper (c : ℝ) (hc : 0 ≤ c) (hc' : 4*z ≤ c*(1+z)^2) :
      16*g k*z^2/(1+z)^4 ≤ c^2*g k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' 2) (gpos k)]
  rcases lt_or_ge z 1 with h|h
  · refine reduce _ (4/3) (upper 1 (by norm_num) (by linarith only [sq_nonneg (z-1)]))
      (hlo.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))) ?_
    cases k
    · simp only [g,l,Bool.false_eq_true,↓reduceIte]
      linarith only [sq_nonneg (29*m-28)]
    · apply quad;norm_num [g,l]
  rcases lt_or_ge z 2 with h'|h'
  · refine reduce _ _ le_rfl hlo (quad ?_)
    have he := below k h h'
    unfold discLo at he
    field_simp
    apply le_of_mul_le_mul_left _ (show 0 < z by linarith)
    linarith only [he]
  rcases lt_or_ge z 4 with h4|h4
  · refine reduce _ _ le_rfl (hhi h') (quad ?_)
    have he := across k h' h4
    unfold disc at he
    field_simp
    linarith only [he]
  · refine reduce ((16/25)^2*g k) 2 ?_ ?_ (quad ?_)
    · apply upper (16/25) (by norm_num)
      linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 16*z-4 by linarith)]
    · refine (hhi h').trans ?_
      unfold top
      linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ z-2 by linarith)]
    · cases k <;> norm_num [g,l]

lemma top_est {r w : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 1/8 ≤ r*(1-r)*w) :
    let z := r/(1-r)
    let C := 16*r^2*w*(1-r*(2-r)*w)
    C ≤ 4*z/(2+z) ∧ (2 ≤ z → C ≤ top z) := by
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have h2 : 0 < 2-r := by linarith
  have he : 4*(r/(1-r))/(2+r/(1-r)) = 4*r/(2-r) := by field_simp;ring
  dsimp only
  rw [he]
  constructor
  · rw [le_div_iff₀ h2]
    linarith only [mul_nonneg h0.le (sq_nonneg (1-2*r*(2-r)*w))]
  · intro hz
    have hr' := (le_div_iff₀ h1).mp hz
    have hq : 0 ≤ (2-r)*(r*(1-r)*w+1/8)-(1-r) := by
      linarith only [mul_le_mul_of_nonneg_left hw h2.le,hr']
    unfold top
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hw) hq]

lemma mix_edge (k : Bool) {r w m : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 1/8 ≤ r*(1-r)*w) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    16*g k*r^2*(1-r)^2*m^2 + 16*l k*r^2*(1-r*(2-r)*w)*w*m*(1-m) ≤ 601/1000 := by
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  obtain ⟨h,h'⟩ := top_est hr hw
  have he := regions k (div_nonneg h0.le h1.le) hm h h'
  have hx : 16*g k*(r/(1-r))^2/(1+r/(1-r))^4 = 16*g k*r^2*(1-r)^2 := by
    field_simp
    ring
  rw [hx] at he
  linarith only [he]

lemma mix_hull {a b G L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : G ≤ 9/16) (hl : L ≤ 1) (hc : G+5/2*L ≤ 11/4)
    (h : ∀ k, a*g k + b*l k ≤ 601/1000) :
    a*G+b*L ≤ 601/1000 := by
  have h0 : a*(1/4)+b*1 ≤ 601/1000 := h true
  have h1 : a*(9/16)+b*(7/8) ≤ 601/1000 := h false
  rcases le_total (5/2*a) b with hu|hu
  · linarith only [h0,mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
  · linarith only [h1,mul_le_mul_of_nonneg_left hc hb,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hu)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Narrow
