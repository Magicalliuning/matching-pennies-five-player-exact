import GateTangent
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Filter Topology
variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}
variable {α β g z A B D l j q : ℝ}

lemma step_exists (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hz : z∈Set.Ioo (0:ℝ) 1) (hg : 0<g) (l : ℝ) :
    ∃ q, 0<q ∧ 0<1-l*q ∧ 0<1-q ∧ priorX x l q∈Set.Ioo (0:ℝ) 1 ∧
      priorY y l q∈Set.Ioo (0:ℝ) 1 ∧ priorZ z g q∈Set.Ioo (0:ℝ) 1 := by
  have h0 : ContinuousAt (fun a => 1-l*a) 0 := by fun_prop
  have h1 : ContinuousAt (fun a : ℝ => 1-a) 0 := by fun_prop
  have h2 : ContinuousAt (priorX x l) 0 := by unfold priorX;fun_prop (disch := norm_num)
  have h3 : ContinuousAt (priorY y l) 0 := by unfold priorY;fun_prop (disch := norm_num)
  have h4 : ContinuousAt (priorZ z g) 0 := by unfold priorZ;fun_prop (disch := positivity)
  have h0' : ∀ᶠ q in 𝓝 (0:ℝ), 0<1-l*q := h0.eventually (lt_mem_nhds (by norm_num))
  have h1' : ∀ᶠ q in 𝓝 (0:ℝ), 0<1-q := h1.eventually (lt_mem_nhds (by norm_num))
  have h2' : ∀ᶠ q in 𝓝 (0:ℝ), priorX x l q∈Set.Ioo (0:ℝ) 1 :=
    h2.eventually (isOpen_Ioo.mem_nhds (by simpa [priorX] using hx))
  have h3' : ∀ᶠ q in 𝓝 (0:ℝ), priorY y l q∈Set.Ioo (0:ℝ) 1 :=
    h3.eventually (isOpen_Ioo.mem_nhds (by simpa [priorY] using hy))
  have h4' : ∀ᶠ q in 𝓝 (0:ℝ), priorZ z g q∈Set.Ioo (0:ℝ) 1 :=
    h4.eventually (isOpen_Ioo.mem_nhds (by simpa [priorZ] using hz))
  have he := (h0'.and (h1'.and (h2'.and (h3'.and h4')))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ q in 𝓝[>] (0:ℝ), 0<q from self_mem_nhdsWithin).and he).exists

lemma Direction.sum (h : Direction r t p b x y s g α β) : 1<α+β := by
  have hh : 2-x-y ≤ (1-y)*α+(1-x)*β := by
    apply le_of_mul_le_mul_left _ h.base.range.1
    rw [←h.balance]
    unfold theta
    linarith only [h.base.range.2]
  by_contra! hn
  rcases le_total x y with hl|hl
  · linarith only [hh,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h.base.xpos.2.le),
      mul_le_mul_of_nonneg_right hl h.L0,h.base.ypos.2]
  linarith only [hh,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h.base.ypos.2.le),
    mul_le_mul_of_nonneg_right hl h.R0,h.base.xpos.2]

lemma strict_margin (hα : 0≤α) (hβ : 0≤β) (hs : 1<α+β)
    (hq : 0<q) (hh : margin α β ((1-α+β)/2) q ≤ 0) :
    0<α ∧ 0<β ∧ (α+β-1)^2<4*α*β := by
  unfold margin at hh
  have hn := mul_nonneg (mul_nonneg hα (sq_nonneg ((1-α+β)/2))) hq.le
  have h0 : (α+β-1)^2≤4*α*β := by linarith only [hh,hn]
  have hz : 0 < 4*α*β := lt_of_lt_of_le (pow_pos (sub_pos.mpr hs) 2) h0
  have h2 : 0<β := pos_of_mul_pos_right hz (by positivity)
  have h1 : 0<α := pos_of_mul_pos_right (pos_of_mul_pos_left hz hβ) (by norm_num)
  refine ⟨h1,h2,?_⟩
  by_contra! he
  have hl : 0<((1-α+β)/2)^2 := by linarith only [h2,he]
  linarith only [he,hh,mul_pos (mul_pos h1 hl) hq]

theorem Direction.strict (h : Direction r t p b x y s g α β) :
    0<α ∧ 0<β ∧ (α+β-1)^2<4*α*β := by
  obtain ⟨q,hq,hu,ht,h1,h2,h3⟩ := step_exists h.base.xpos h.base.ypos
    (prob_live h.axis b) h.up ((1-α+β)/2)
  exact strict_margin h.L0 h.R0 h.sum hq (h.bound hu ht hq h1 h2 h3)

theorem Direction.both (h : Direction r t p b x y s g α β) :
    u r t p b (!b) < u r t p b b ∧ v r t p b (!b) < v r t p b b := by
  obtain ⟨h1,h2,_⟩ := h.strict
  have hi := h.base.range.1
  have hj := h.base.bpos
  constructor
  · have hv : gauge p r b (u r t p b)<u r t p b b := by
      rw [h.lift,h.base.bright]
      exact lt_mul_of_one_lt_right (mul_pos (mul_pos h.base.ypos.1 hi) hj)
        (lt_add_of_pos_right _ (mul_pos h1 h.up))
    by_contra! hh
    unfold gauge linear at hv
    linarith only [hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (prob_range (p r.e) b).2)]
  have hv : gauge p r b (v r t p b)<v r t p b b := by
    rw [h.more,h.base.dull]
    exact lt_mul_of_one_lt_right (mul_pos (mul_pos h.base.xpos.1 hi) hj)
      (lt_add_of_pos_right _ (mul_pos h2 h.up))
  by_contra! hh
  unfold gauge linear at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (prob_range (p r.e) b).2)]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
