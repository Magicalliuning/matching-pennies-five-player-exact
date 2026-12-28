import WidePoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Signal
open Wide
noncomputable section
variable (s j : Signal)

lemma level_cost : s.cost ≤ s.level := by
  unfold level cost
  linarith only [mul_nonneg (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))
    (mul_nonneg s.ha s.hc),congrArg (fun u => s.p*(1-s.p)*u) s.sum]

lemma level_bound : s.level ≤ (1/4+s.cost)^2 := by
  let t := s.p*(1-s.p)
  have ht : 0 ≤ t := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  have hl : t ≤ 1/4 := by unfold t; nlinarith only [sq_nonneg (2*s.p-1)]
  have hu : (1-s.a)*(1-s.c) ≤ (1+s.m)^2/4 := by
    rw [show 1+s.m = (1-s.a)+(1-s.c) by linarith only [s.sum]]
    nlinarith only [sq_nonneg ((1-s.a)-(1-s.c))]
  have h1 : t*s.m^2 ≤ 1/4 :=
    le_trans (mul_le_of_le_one_right ht (pow_le_one₀ s.hm s.wm)) hl
  change t*((1-s.a)*(1-s.c)) ≤ (1/4+t*s.m)^2
  linarith only [mul_le_mul_of_nonneg_left hu ht,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]

lemma cost_of_lo (h : lo ≤ s.level) : 1/10 ≤ s.cost := by
  by_contra! hh
  have he := pow_lt_pow_left₀ (add_lt_add_right hh (1/4:ℝ))
    (add_nonneg (by norm_num : (0:ℝ) ≤ 1/4) s.cost_nn) (by decide : 2 ≠ 0)
  unfold lo at h
  linarith only [he,h,s.level_bound]

lemma live_cost (h : 0 < s.cost) : s.p ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < s.m := by
  have hh := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  have hv := pos_of_mul_pos_left h s.hm
  exact ⟨⟨pos_of_mul_pos_left hv (sub_nonneg.mpr s.hp.2),
    sub_pos.mp (pos_of_mul_pos_right hv s.hp.1)⟩,pos_of_mul_pos_right h hh⟩

lemma cost_pos (h : lo ≤ s.level) : 0 < s.cost := lt_of_lt_of_le (by norm_num) (s.cost_of_lo h)

lemma umean_cost (h : 0 < s.cost) : 0 < s.U ∧ 0 < s.mean ∧ 0 < s.op := by
  obtain ⟨hp,hm⟩ := s.live_cost h
  have he := add_pos_of_nonneg_of_pos s.ha (mul_pos (pow_pos hp.1 2) hm)
  have hv : 0 < s.mean := add_pos_of_nonneg_of_pos s.ha (mul_pos hp.1 hm)
  refine ⟨he,hv,lt_of_lt_of_le (show 0 < s.U from he) ?_⟩
  rw [s.U_sub,op]
  apply sub_le_sub_left
  rw [div_le_iff₀ hv]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg s.hp.1 s.hm)) h.le

lemma same_cost (h : 0 < s.cost) : 0 < s.same :=
  mul_pos (pow_pos (s.live_cost h).1.1 _) (by linarith only [(s.live_cost h).2,s.sum,s.ha])

lemma g_cost {u : ℝ} (h : u ≤ s.cost) : s.g2 ≤ (1-2*u)^2 := by
  have h1 : 0 ≤ s.U+s.rev.U := add_nonneg s.U_nn s.rev.U_nn
  have h2 : s.U+s.rev.U ≤ 1-2*u := by linarith only [s.U_sum,h]
  unfold g2
  linarith only [pow_le_pow_left₀ h1 h2 2,sq_nonneg (s.U-s.rev.U)]

lemma wide_band_edge (h : s.level ∈ Set.Icc lo hi) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) :
    64*(m*s.same)*(m*s.rev.same+(1-m)*s.rev.U) ≤ 4*bar := by
  have hs : 0 < s.cost := s.cost_pos h.1
  have hp := (s.live_cost hs).1
  let p := s.p
  let q := 1-p
  let y := (1-s.a)*(1-s.c)
  have h0 : 0 < p := hp.1
  have h1 : 0 < q := sub_pos.mpr hp.2
  have ht : p*q ≤ 1/4 := by unfold q;nlinarith only [sq_nonneg (2*p-1)]
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr s.wa) (sub_nonneg.mpr s.wc)
  have h2 : 1/8 ≤ p*q*y := h.1
  have h3 : 1/2 ≤ y := by linarith only [h2,mul_le_mul_of_nonneg_right ht hy]
  have h4 : y ≤ 1-s.c := mul_le_of_le_one_left (sub_nonneg.mpr s.wc) (sub_le_self _ s.ha)
  have h5 : (1-s.c)*s.c ≤ y*(1-y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ y+(1-s.c)-1 by linarith)]
  have ha : s.same*s.rev.same = p*q*s.level := by
    unfold same level p q
    simp only [rev]
    ring
  have hb : s.same*(s.rev.U-s.rev.same)*q^2 ≤ p*(2-p)*s.level*(p*q-s.level) := by
    have h6 : 0 < 2-p := by unfold p;linarith [hp.2]
    have he : s.rev.U-s.rev.same = p*(2-p)*s.c := by
      simp only [U,same,rev,p]
      linarith only [congrArg (fun u : ℝ => u*(1-s.p)^2) s.sum]
    rw [he]
    change p^2*(1-s.c)*(p*(2-p)*s.c)*q^2 ≤ p*(2-p)*(p*q*y)*(p*q-p*q*y)
    linarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ p^3*(2-p)*q^2 by positivity)]
  have hu := side_bound hp h hm
  change 16*p*q*s.level*m*q^2 + 16*p*(2-p)*s.level*(p*q-s.level)*m*(1-m) ≤ bar*q^2 at hu
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h1)
  linarith only [hu,congrArg (fun u : ℝ => u*m*q^2) ha,
    mul_le_mul_of_nonneg_right hb (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]

theorem wide_band (h : s.level ∈ Set.Icc lo hi) : s.joined j ≤ bar := by
  have hs : 0 < s.cost := s.cost_pos h.1
  have hv : s.rev.level ∈ Set.Icc lo hi := s.level_rev.symm ▸ h
  have hz :=
    mix_both (s.same_cost hs) (s.rev.same_cost (by rwa [s.cost_same]))
      (s.umean_cost hs).1 (s.rev.umean_cost (by rwa [s.cost_same])).1
      j.hm j.ha j.hc (by linarith only [j.sum])
      (show 16*s.U*s.rev.U ≤ 4*bar by
        have he := s.g_cost (s.cost_of_lo h.1)
        unfold g2 at he
        unfold bar
        linarith only [he])
      (fun _ hm => s.wide_band_edge h hm)
      (fun _ hm => by
        have hg := s.rev.wide_band_edge hv hm
        rwa [s.invol] at hg)
  unfold joined mass2
  change 16*(j.m*s.same+j.a*s.U)*(j.m*s.rev.same+j.c*s.rev.U) ≤ _
  linarith only [hz]

theorem wide_both (hp : s.p=j.p) (h : bar < s.joined j)
    (hs : lo ≤ s.level) : hi < s.level ∧ hi < j.level := by
  have h1 : hi < s.level := by
    by_contra! he
    exact not_lt.mpr (s.wide_band j ⟨hs,he⟩) h
  refine ⟨h1,?_⟩
  by_contra! hj
  let f (u : ℝ) := s.p*(1-s.p)*
    ((1-((1-u)*s.a+u*j.a))*(1-((1-u)*s.c+u*j.c)))
  have hc : Continuous f := by unfold f;fun_prop
  have h0 : f 0 = s.level := by simp [f,level]
  have h2 : f 1 = j.level := by simp [f,level,hp]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show hi ∈ Set.Icc (f 1) (f 0) by rw [h0,h2];exact ⟨hj,h1.le⟩)
  have hb : (s.blend j u hu).level ∈ Set.Icc lo hi := by
    change f u ∈ _
    rw [he];norm_num [lo,hi]
  have htop : 0 < s.joined j := lt_trans (by norm_num [bar]) h
  rcases le_total (s.joined j) (s.joined s) with hh|hh
  · have h3 := s.blend_right j s u hu hh le_rfl
    rw [s.joined_comm (s.blend j u hu) rfl] at h3
    exact not_lt.mpr (h3.trans ((s.blend j u hu).wide_band s hb)) h
  · have h4 : s.joined j ≤ j.joined j := by
      by_contra! hn
      have h5 : 0 ≤ j.joined j :=
        mul_nonneg (mul_nonneg (by norm_num) (j.mass2_nn _)) (j.rev.mass2_nn _)
      linarith only [s.cauchy2 j hp,mul_le_mul_of_nonneg_right hh h5,
        mul_lt_mul_of_pos_left hn htop]
    have h3 := s.blend_right j j u hu (s.joined_comm j hp).le h4
    rw [j.joined_comm (s.blend j u hu) hp.symm] at h3
    exact not_lt.mpr (h3.trans ((s.blend j u hu).wide_band j hb)) h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge.Signal
