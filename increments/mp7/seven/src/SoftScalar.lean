import SoftHigh
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {g : Kernel} {r : Triangle} {b : Bool}
  {m s u z q x H T : ℝ}

lemma root_strong (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    0 < headScore 2 x (pairBias x) ∧
      619/1000 < 128*(headScore 2 x (pairBias x))^2 := by
  obtain ⟨v,hv,hv',_⟩ := threshold_interval
  have h1 := hv'.trans_le ((exact_max hx he).2 hv.1)
  have h0 : 0 < Vlo := by norm_num [Vlo]
  exact ⟨h0.trans h1,lt_trans (by norm_num [Vlo] : 619/1000 < 128*Vlo^2)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h1 h0.le (by decide)) (by norm_num))⟩

theorem soft_scalar (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (h : s*u ≤ 4/9)
    (h1 : H ≤ get s u z m * q^2) (h2 : T ≤ ret s u z m * (1-q)^2)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min H T ≤ headScore 2 x (pairBias x) := by
  rcases lt_or_ge m (9/10) with hv|hv
  · have hw := low hs hu hz ⟨hm.1,hv⟩ h
    have hg := get_nn hs.1 hu.1 hz.1 m
    have hn := ret_nn hs hu hz hm h
    have hc : (q*(1-q))^2 ≤ (1/4:ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg hq.1 (sub_nonneg.mpr hq.2))
        (by linarith only [sq_nonneg (2*q-1)]) 2
    obtain ⟨hh,hh'⟩ := root_strong hx he
    by_contra! hbad
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hbad
    have hh0 := mul_lt_mul_of_pos_left (hb.trans_le h2) hh
    have hh1 := mul_lt_mul_of_pos_right (ha.trans_le h1) (hh.trans (hb.trans_le h2))
    linarith only [hh',hh0,hh1,hw,mul_le_mul_of_nonneg_left hc (mul_nonneg hg hn)]
  obtain ⟨a,ha,hg,ht⟩ := high hs hu hz ⟨hv,hm.2⟩ h
  rw [hg] at h1
  exact (min_le_min h1 (h2.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)))).trans
    (balanced_dominates (m:=2) (by decide) hx rfl ((balance hx).mp he) ha hq)

theorem soft_triangle (ht : Admissible t)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : s*u ≤ 4/9)
    (huse : Uses (star r.k) g) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (h1 : winMass t b p ≤ s*u*z * pay t p b r.teamᶜ g)
    (h2 : winMass t (!b) p ≤ pay t p (!b) r.teamᶜ (rebate (1-z*(s+u-s*u)) (s*u*(1-z)) g))
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 x (pairBias x) := by
  have hk : r.k ∉ r.teamᶜ := by simp [Triangle.team]
  have hc : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  have hsu := mul_nonneg hs.1 hu.1
  obtain ⟨q,hq,ha,hb⟩ := two_col ht hk hc huse hg
    (mul_nonneg hsu (sub_nonneg.mpr hz.2)) (core_fee hs hu hz h) p b
  have hh := h1.trans (mul_le_mul_of_nonneg_left ha (mul_nonneg hsu hz.1))
  rw [←mul_assoc] at hh
  have hf := soft_scalar hs hu hz (avg_unit p hg) hq h hh (h2.trans hb) hx he
  cases b
  · rw [min_comm];exact hf
  · exact hf

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
