import PairCert
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
open Wedge
noncomputable section
variable {p m a c : ℝ}

def diagonal (p a c : ℝ) :=
  16*(p^2*(1-c)^2 + (1-p^2)*a^2)*((1-p)^2*(1-a)^2+(1-(1-p)^2)*c^2)

lemma arm_max (hp : p ∈ Set.Icc (1/5:ℝ) (1/2)) (hm : 3/5 ≤ m)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+m+c=1) :
    diagonal p a c + 4*a*c*(2*m^2-1) ≤ Phi p m := by
  have h0 : 0 ≤ m := by linarith
  have h1 : 0 ≤ 1-2*p := by linarith [hp.2]
  have h2 : p^2 ≤ 1/4 := by nlinarith [hp.1,hp.2]
  have h3 : 1/4 ≤ (1-p)^2 := by nlinarith [hp.2]
  have h4 : a ≤ 2/3*m := by linarith
  have h5 : 0 ≤ 2*(1-p)^2*(m*(1-2*p^2)-a)-(m/4-a/2) := by
    have hv : (1-p)^2-1/4 ≤ 3*(1/4-p^2) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 4*p by linarith [hp.1])]
    have hu := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h3)
    have hw := mul_le_mul_of_nonneg_right h3 (mul_nonneg h0 (sub_nonneg.mpr h2))
    linarith only [hu,hw,mul_le_mul_of_nonneg_right hv h0]
  have hl : 0 ≤ 2*a*m*(1-p)^2*(m*(1-2*p^2)-a) +
      c*(m^2*(1-2*p)-2*m*p^2*a-a^2)-a*(2*m^2-1)/4 := by
    have hq := mul_nonneg (mul_nonneg ha h0) h5
    have hr := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h0 ha) hc)
    have hx := congrArg (fun z : ℝ => z^2) (show a+c=1-m by linarith only [hs])
    linarith only [hq,hr,mul_nonneg (mul_nonneg hc (sq_nonneg m)) h1,
      mul_nonneg ha (sq_nonneg (a-c)),congrArg (fun z : ℝ => a*z) hx,
      congrArg (fun z : ℝ => m*a*z) hs]
  have he : Phi p m - diagonal p a c = 16*c*(2*a*m*(1-p)^2*(m*(1-2*p^2)-a) +
      c*(m^2*(1-2*p)-2*m*p^2*a-a^2)) := by
    unfold Phi diagonal
    rw [show c=1-a-m by linarith only [hs]]
    ring
  linarith only [he,mul_nonneg hc hl]

lemma needed_bias {w q : ℝ} (hs : m ≤ w) (hm : 0 ≤ m)
    (_hp : p ∈ Set.Icc (0:ℝ) (1/2))
    (hu : 16/25 ≤ p*(1-p)*(1+m)^2)
    (hq : q ≤ 1/2) (ht : q*(1-q)*(1+w)^2 ≤ 16/25) (hq' : 0 < q) :
    q ≤ p := by
  by_contra! hl
  have ha : p*(1-p) < q*(1-q) := by
    linarith only [mul_pos (sub_pos.mpr hl) (show 0 < 1-p-q by linarith)]
  have h1 : 0 < 1+m := by linarith
  have he := mul_lt_mul_of_pos_right ha (sq_pos_of_pos h1)
  exact (not_lt.mpr (ht.trans hu)) (he.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h1.le (by linarith : 1+m ≤ 1+w) 2)
      (mul_nonneg hq'.le (by linarith))))

lemma symm_range (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+m+c=1)
    (hu : hi ≤ p*(1-p)*((1-a)*(1-c))) (hd : tau < diagonal p a c) :
    73/100 ≤ m ∧ tau < Phi p m ∧ (1/3 ≤ p ∨ (29/100 ≤ p ∧ 7/8 ≤ m)) := by
  have hv : 16/25 ≤ p*(1-p)*(1+m)^2 := by
    unfold hi at hu
    linarith only [hu,mul_nonneg (mul_nonneg hp.1 (show 0≤1-p by linarith [hp.2]))
        (sq_nonneg (a-c)),congrArg (fun z : ℝ => p*(1-p)*z^2)
      (show 2-a-c=1+m by linarith)]
  have hp0 : 1/5 ≤ p := needed_bias hm.2 hm.1 hp hv (by norm_num) (by norm_num) (by norm_num)
  have hm0 : 3/5 ≤ m := by
    have hg := mul_le_mul_of_nonneg_right
      (show p*(1-p) ≤ 1/4 by nlinarith only [sq_nonneg (2*p-1)]) (sq_nonneg (1+m))
    by_contra! hx
    linarith only [hv,hg,pow_lt_pow_left₀ (show 1+m<1+3/5 by linarith)
      (show 0 ≤ 1+m by linarith [hm.1]) (by decide : 2 ≠ 0)]
  have he := arm_max ⟨hp0,hp.2⟩ hm0 ha hc hs
  have hbound (hh : 0 ≤ 1-2*m^2) : tau < Phi p m+(1-m)^2*(1-2*m^2) := by
    have hg : 4*a*c ≤ (1-m)^2 := by
      rw [show 1-m=a+c by linarith]
      linarith only [sq_nonneg (a-c)]
    linarith only [hd,he,mul_le_mul_of_nonneg_right hg hh]
  have hm1 : 2/3 ≤ m := by
    by_contra! hx
    have hy : 9/25 ≤ p := needed_bias hx.le hm.1 hp hv (by norm_num) (by norm_num) (by norm_num)
    exact not_lt.mpr (rectangle_wide hy (by linarith [hp.2]) hm0 hx)
      (hbound (by nlinarith only [pow_le_pow_left₀ hm.1 hx.le 2]))
  have hs0 : 0 ≤ 2*m^2-1 := by
    by_contra! hn
    have hx : m < 71/100 := by
      by_contra! hh
      linarith only [hn,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤71/100) hh 2]
    have hy : 8/25 ≤ p := needed_bias hx.le hm.1 hp hv (by norm_num) (by norm_num) (by norm_num)
    exact not_lt.mpr (rectangle_narrow hy (by linarith [hp.2]) hm1 hx)
      (hbound (by linarith))
  have hs1 : tau < Phi p m := by linarith only [hd,he,mul_nonneg (mul_nonneg ha hc) hs0]
  have hm2 : 73/100 ≤ m := by
    by_contra! hx
    have hy : 3/10 ≤ p := needed_bias hx.le hm.1 hp hv (by norm_num) (by norm_num) (by norm_num)
    rcases lt_or_ge p (2/5) with h|h
    · exact not_lt.mpr (rectangle_left hy h hm1 hx) hs1
    · exact not_lt.mpr (rectangle_right h (by linarith [hp.2]) hm1 hx) hs1
  refine ⟨hm2,hs1,?_⟩
  rcases le_or_gt (1/3) p with h|h
  · exact .inl h
  have hm3 : 7/8 ≤ m :=
    le_of_not_gt (fun hx => not_lt.mpr (rectangle_third hp0 h hm2 hx) hs1)
  right
  refine ⟨?_,hm3⟩
  rcases hm.2.eq_or_lt with hh|hh
  · rw [hh] at hs1
    unfold Phi tau at hs1
    by_contra! hx
    have h0 : 0 ≤ p*(1-p) := mul_nonneg hp.1 (by linarith)
    have h1 : p*(1-p) ≤ 29/100*(1-29/100) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 1-p-29/100 by linarith)]
    linarith only [hs1,pow_le_pow_left₀ h0 h1 2]
  exact le_of_not_gt (fun hx => not_lt.mpr (rectangle_edge hp0 hx hm3 hh) hs1)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
