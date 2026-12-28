import SharpEnd
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Sharp
noncomputable section

def g (k : Bool) : ℝ := if k then 1/4 else 9/16
def l (k : Bool) : ℝ := if k then 1 else 103/128
def top (z : ℝ) := 9*z*(46-9*z)/256
def disc (k : Bool) (z : ℝ) :=
  9/4 * (l k*top z*(1+z)^4 - 16*g k*z^2) - (l k*top z)^2*(1+z)^4
def discLo (z : ℝ) :=
  9/4*(l false*4*z*(2+z)*(1+z)^4 - 16*g false*z^2*(2+z)^2) -
    (l false*4*z)^2*(1+z)^4

lemma gpos (k : Bool) : 0 ≤ g k := by cases k <;> norm_num [g]
lemma lpos (k : Bool) : 0 ≤ l k := by cases k <;> norm_num [l]

lemma piece_a {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ disc true ((14/9+13/6*u)/(1+u)) := by
  unfold disc top g l
  simp only [↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma piece_b {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ disc true ((13/6+89/36*u)/(1+u)) := by
  unfold disc top g l
  simp only [↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma piece_c {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ disc true ((89/36+25/9*u)/(1+u)) := by
  unfold disc top g l
  simp only [↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma piece_d {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ disc true ((25/9+4*u)/(1+u)) := by
  unfold disc top g l
  simp only [↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma piece_e {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ disc false ((14/9+4*u)/(1+u)) := by
  unfold disc top g l
  simp only [Bool.false_eq_true,↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma piece_f {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ discLo ((72/67+14/9*u)/(1+u)) := by
  unfold discLo g l
  simp only [Bool.false_eq_true,↓reduceIte]
  field_simp
  ring_nf
  positivity

lemma across (k : Bool) {z : ℝ} (hz : 14/9 ≤ z) (hz' : z < 4) : 0 ≤ disc k z := by
  cases k
  · obtain ⟨u,hu,he⟩ := rescale hz hz'
    rw [he];exact piece_e hu
  rcases lt_or_ge z (13/6) with ha|ha
  · obtain ⟨u,hu,he⟩ := rescale hz ha
    rw [he];exact piece_a hu
  rcases lt_or_ge z (89/36) with hb|hb
  · obtain ⟨u,hu,he⟩ := rescale ha hb
    rw [he];exact piece_b hu
  rcases lt_or_ge z (25/9) with hc|hc
  · obtain ⟨u,hu,he⟩ := rescale hb hc
    rw [he];exact piece_c hu
  obtain ⟨u,hu,he⟩ := rescale hc hz'
  rw [he];exact piece_d hu

lemma quad75 {A B m : ℝ} (h : B^2 ≤ 9/4*(B-A)) :
    A*m^2+B*m*(1-m) ≤ 9/16 := by
  linarith only [sq_nonneg (B*m-9/8),mul_le_mul_of_nonneg_right h (sq_nonneg m)]

lemma regions75 (k : Bool) {z m : ℝ} (hz : 0 ≤ z) (hm : m ∈ Set.Icc (0:ℝ) 1)
    {C : ℝ} (hlo : C ≤ 4*z/(2+z)) (hhi : 14/9 ≤ z → C ≤ top z) :
    (16*g k*z^2/(1+z)^4)*m^2 + (l k*C)*m*(1-m) ≤ 9/16 := by
  have reduce (A B : ℝ) (ha : 16*g k*z^2/(1+z)^4 ≤ A) (hb : C ≤ B)
      (hd : A*m^2+(l k*B)*m*(1-m) ≤ 9/16) :
      (16*g k*z^2/(1+z)^4)*m^2+(l k*C)*m*(1-m) ≤ 9/16 :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg m))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (lpos k)) hm.1) (sub_nonneg.mpr hm.2))) hd
  have upper (c : ℝ) (hc : 0 ≤ c) (hc' : 4*z ≤ c*(1+z)^2) :
      16*g k*z^2/(1+z)^4 ≤ c^2*g k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' 2) (gpos k)]
  have first : 16*g k*z^2/(1+z)^4 ≤ g k := by
    simpa only [one_pow,one_mul] using upper 1 (by norm_num) (by linarith only [sq_nonneg (z-1)])
  rcases lt_or_ge z (14/9) with h|h
  · cases k
    · rcases lt_or_ge z (72/67) with h'|h'
      · refine reduce _ (144/103) first (hlo.trans ((div_le_iff₀ (by positivity)).mpr
          (by linarith))) ?_
        simp only [g,l,Bool.false_eq_true,↓reduceIte]
        linarith only [sq_nonneg (1-m)]
      · refine reduce _ _ le_rfl hlo (quad75 ?_)
        obtain ⟨u,hu,he⟩ := rescale h' h
        have hg : 0 ≤ discLo z := he.symm ▸ piece_f hu
        unfold discLo at hg
        field_simp
        apply le_of_mul_le_mul_left _ (show 0 < z by linarith)
        linarith only [hg]
    · refine reduce _ (7/4) first (hlo.trans ((div_le_iff₀ (by positivity)).mpr
        (by linarith))) (quad75 ?_)
      norm_num [g,l]
  rcases lt_or_ge z 4 with h4|h4
  · refine reduce _ _ le_rfl (hhi h) (quad75 ?_)
    have he := across k h h4
    unfold disc at he
    field_simp
    linarith only [he]
  · refine reduce ((16/25)^2*g k) (45/32) ?_ ?_ (quad75 ?_)
    · apply upper (16/25) (by norm_num)
      linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 16*z-4 by linarith)]
    · refine (hhi h).trans ?_
      unfold top
      linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 9*z-10 by linarith)]
    · cases k <;> norm_num [g,l]

lemma top_est {r w : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 9/64 ≤ r*(1-r)*w) :
    let z := r/(1-r)
    let C := 16*r^2*w*(1-r*(2-r)*w)
    C ≤ 4*z/(2+z) ∧ (14/9 ≤ z → C ≤ top z) := by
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
    have hq : 0 ≤ (2-r)*(r*(1-r)*w+9/64)-(1-r) := by
      linarith only [mul_le_mul_of_nonneg_left hw h2.le,hr']
    unfold top
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hw) hq]

lemma mix_edge (k : Bool) {r w m : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hw : 9/64 ≤ r*(1-r)*w) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    16*g k*r^2*(1-r)^2*m^2 + 16*l k*r^2*(1-r*(2-r)*w)*w*m*(1-m) ≤ 9/16 := by
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  obtain ⟨h,h'⟩ := top_est hr hw
  have he := regions75 k (div_nonneg h0.le h1.le) hm h h'
  have hx : 16*g k*(r/(1-r))^2/(1+r/(1-r))^4 = 16*g k*r^2*(1-r)^2 := by
    field_simp
    ring
  rw [hx] at he
  linarith only [he]

lemma mix_hull {a b G L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : G ≤ 9/16) (hl : L ≤ 1) (hc : G+8/5*L ≤ 37/20)
    (h : ∀ k, a*g k + b*l k ≤ 9/16) :
    a*G+b*L ≤ 9/16 := by
  have h0 : a*(1/4)+b*1 ≤ 9/16 := h true
  have h1 : a*(9/16)+b*(103/128) ≤ 9/16 := h false
  rcases le_total (8/5*a) b with hu|hu
  · linarith only [h0,mul_le_mul_of_nonneg_left hc ha,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
  · linarith only [h1,mul_le_mul_of_nonneg_left hc hb,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hu)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Sharp
