import SoftCap
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
open Wedge
noncomputable section

variable {a m s t z : ℝ}

def ret (s t z m : ℝ) := 1-z*(s+t-s*t)-s*t*(1-z)*m
def get (s t z m : ℝ) := s*t*z*premium m

lemma core_fee (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : s*t ≤ 4/9) :
    s*t*(1-z) ≤ 4/9*(1-z*(s+t-s*t)) := by
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz.2),
    mul_nonneg hz.1 (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2))]

lemma ret_nn (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) 1) (h : s*t ≤ 4/9) :
    0 ≤ ret s t z m := by
  have hr := mul_nonneg (mul_nonneg hs.1 ht.1) (sub_nonneg.mpr hz.2)
  unfold ret
  linarith only [core_fee hs ht hz h,hr,mul_le_of_le_one_right hr hm.2]

lemma poly (ha : a ∈ Set.Icc (0:ℝ) (2/3)) (hm : m ∈ Set.Ico (0:ℝ) (9/10)) :
    36*a^2*m*(1-a^2*m)^4 ≤ (619/1000:ℝ)^2*(10-m)*(2-a*(1+m))^2 := by
  rw [←sub_nonneg]
  obtain ⟨v,hv,h2⟩ := rescale hm.1 hm.2
  rcases ha.2.eq_or_lt with he|he
  · rw [he,h2];field_simp;ring_nf;positivity
  · obtain ⟨u,hu,h1⟩ := rescale ha.1 he
    rw [h1,h2];field_simp;ring_nf;positivity

lemma low_gain (ha : a ∈ Set.Icc (0:ℝ) (2/3)) (hm : m ∈ Set.Ico (0:ℝ) (9/10)) :
    2*a*premium m*(1-a^2*m)^2 ≤ (619/1000)*(2-a*(1+m)) := by
  have hm' : m ∈ Set.Icc (0:ℝ) 1 := ⟨hm.1,by linarith only [hm.2]⟩
  have h1 : 0 < 10-m := by linarith only [hm.2]
  have h2 : 0 < 2-a*(1+m) := by
    linarith only [mul_le_mul ha.2 (show 1+m ≤ 2 by linarith only [hm'.2])
      (add_nonneg zero_le_one hm.1) (by norm_num)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,premium_sq hm']
  field_simp
  linarith only [poly ha hm]

lemma low_pair (ha : a ∈ Set.Icc (0:ℝ) (2/3)) (hm : m ∈ Set.Ico (0:ℝ) (9/10)) (z : ℝ) :
    8*(get a a z m * ret a a z m) ≤ 619/1000 := by
  have h1 := ha.1
  have h2 := premium_nn m
  have h3 : 0 < 2-a*(1+m) := by
    linarith only [mul_le_mul ha.2 (show 1+m ≤ 2 by linarith only [hm.2])
      (add_nonneg zero_le_one hm.1) (by norm_num)]
  apply le_of_mul_le_mul_right _ h3
  unfold get ret
  linarith only [low_gain ha hm,mul_nonneg (mul_nonneg h1 h2)
    (sq_nonneg ((1-a^2*m)-2*z*a*(2-a*(1+m))))]

theorem low (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Ico (0:ℝ) (9/10)) (h : s*t ≤ 4/9) :
    8*(get s t z m * ret s t z m) ≤ 619/1000 := by
  let a := Real.sqrt (s*t)
  have h0 := mul_nonneg hs.1 ht.1
  have he : a^2=s*t := Real.sq_sqrt h0
  have ha : a ∈ Set.Icc (0:ℝ) (2/3) :=
    ⟨Real.sqrt_nonneg _,le_of_sq_le_sq (by linarith only [h,he]) (by norm_num)⟩
  have hg : get s t z m = get a a z m := by unfold get;rw [←sq a,he]
  have hl : 0 ≤ get a a z m := mul_nonneg (mul_nonneg (sq_nonneg a |>.trans_eq (sq a)) hz.1)
    (premium_nn _)
  have hu : ret s t z m ≤ ret a a z m := by
    have hh : 2*a ≤ s+t :=
      le_of_sq_le_sq (by linarith only [sq_nonneg (s-t),he]) (add_nonneg hs.1 ht.1)
    unfold ret
    rw [←sq a,he]
    linarith only [mul_le_mul_of_nonneg_left hh hz.1]
  rw [hg]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hl)
    (by norm_num : (0:ℝ)≤8)).trans (low_pair ha hm z)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
