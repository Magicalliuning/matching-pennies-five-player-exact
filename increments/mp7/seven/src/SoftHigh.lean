import SoftPoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
noncomputable section
variable {m s t z : ℝ}

lemma premium_le (hm : m ∈ Set.Icc (0:ℝ) 1) : premium m ≤ Real.sqrt m := by
  have hu : 0 < 10-m := by linarith only [hm.2]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [premium_sq hm,Real.sq_sqrt hm.1,div_le_iff₀ hu]
  linarith only [mul_nonneg hm.1 (sub_nonneg.mpr hm.2)]

lemma loss {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) u)
    (h : 9/10 ≤ u^2) (he : (10-u^2)*v^2=9*u^2) :
    77/100*(1-u)^2 ≤ 46/100*(u-v) := by
  have hx : 237/250 ≤ u := le_of_sq_le_sq (by linarith only [h]) hu.1
  have hy : 89/100 ≤ v^2 := by
    linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg v),h]
  have hz : v^2*(1-u) ≤ 9*(u-v) := by
    apply le_of_mul_le_mul_right _ (show 0<1+u by linarith only [hx])
    linarith only [he,mul_nonneg (sub_nonneg.mpr hv.2)
      (sub_nonneg.mpr (hv.2.trans hu.2))]
  linarith only [hz,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hu.2),hu.2]

lemma loss_m (hm : m ∈ Set.Icc (9/10:ℝ) 1) :
    77/100*(1-Real.sqrt m)^2 ≤ 46/100*(Real.sqrt m-premium m) := by
  have h0 : 0 ≤ m := by linarith only [hm.1]
  have h1 : m ∈ Set.Icc (0:ℝ) 1 := ⟨h0,hm.2⟩
  have he := Real.sq_sqrt h0
  apply loss ⟨Real.sqrt_nonneg _,le_of_sq_le_sq (by linarith only [he,hm.2]) zero_le_one⟩
    ⟨premium_nn _,premium_le h1⟩ (he.symm ▸ hm.1)
  rw [he,premium_sq h1,mul_div_cancel₀ _ (show 10-m≠0 by linarith only [hm.2])]

lemma place {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (77/100)) (hb : b ∈ Set.Icc (0:ℝ) a) :
    2*(a^3-b^3) ≤ 3*(77/100)*(a^2-b^2) := by
  have h0 := ha.1
  have h1 := hb.1
  linarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity),
    mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (pow_le_pow_left₀ hb.1 hb.2 2))]

lemma get_nn (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : 0 ≤ z) (m : ℝ) :
    0 ≤ get s t z m := mul_nonneg (mul_nonneg (mul_nonneg hs ht) hz) (premium_nn _)

theorem high (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (9/10:ℝ) 1) (h : s*t ≤ 4/9) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, get s t z m = x^3 ∧ ret s t z m ≤ triB x := by
  let a := cr (s*t*z*Real.sqrt m)
  let x := cr (get s t z m)
  have hp := mul_nonneg (mul_nonneg hs.1 ht.1) hz.1
  have hm0 : 0 ≤ m := by linarith only [hm.1]
  have hu := mul_nonneg hp (Real.sqrt_nonneg m)
  have hv := get_nn hs.1 ht.1 hz.1 m
  have ha : a^3=s*t*z*Real.sqrt m := cr_cube hu
  have hx : x^3=s*t*z*premium m := cr_cube hv
  have ha0 : 0 ≤ a := cr_nonneg hu
  have hx0 : 0 ≤ x := cr_nonneg hv
  have hxa : x ≤ a := cube_le hx0 (by
    rw [hx,ha]
    exact mul_le_mul_of_nonneg_left (premium_le ⟨hm0,hm.2⟩) hp)
  have ha1 : a ≤ 77/100 := by
    apply cube_le ha0
    rw [ha]
    have hh : Real.sqrt m ≤ 1 :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hm0,one_pow];exact hm.2) zero_le_one
    exact le_trans (mul_le_of_le_one_right hp hh)
      ((mul_le_of_le_one_right (mul_nonneg hs.1 ht.1) hz.2).trans (h.trans (by norm_num)))
  have hg : (a^2)^3=(s*z)*(t*z)*(s*t*m) := by
    rw [←pow_mul,mul_comm (2:ℕ) 3,pow_mul,ha,mul_pow,Real.sq_sqrt hm0]
    ring
  have h1 := cube_amgm (mul_nonneg hs.1 hz.1) (mul_nonneg ht.1 hz.1)
    (mul_nonneg (mul_nonneg hs.1 ht.1) hm0) hg.le
  have h2 := place ⟨ha0,ha1⟩ ⟨hx0,hxa⟩
  have h3 := mul_le_mul_of_nonneg_left (loss_m hm) hp
  have h4 : 2*(a^3-x^3)+s*t*z*(1-Real.sqrt m)^2 ≤ 3*(a^2-x^2) := by
    linarith only [ha,hx,h2,h3]
  refine ⟨x,⟨hx0,by linarith only [hxa,ha1]⟩,hx.symm,?_⟩
  unfold ret triB
  linarith only [h1,h4,ha,congrArg (fun u => s*t*z*u) (Real.sq_sqrt hm0)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
