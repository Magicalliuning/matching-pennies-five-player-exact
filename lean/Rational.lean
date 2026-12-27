import PureFinite

namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction

variable {n : ℕ}

lemma rational_near {f : I → ℝ} {x : I} {b : ℝ} (hf : Continuous f) (h : b < f x) :
    ∃ y : I, (∃ r : ℚ, (y:ℝ) = (r:ℝ)) ∧ b < f y := by
  by_cases hx : (x:ℝ) = 0
  · exact ⟨x,⟨0,by simpa only [Rat.cast_zero] using hx⟩,h⟩
  have hx' : 0 < (x:ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx)
  have ho : IsOpen {y | b < f y} := isOpen_lt continuous_const hf
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho x h
  obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn
    (show max 0 ((x:ℝ)-δ) < (x:ℝ) from max_lt hx' (sub_lt_self _ hδ))
  have hp := (max_lt_iff.mp hr1)
  let y : I := ⟨(r:ℝ),hp.1.le,hr2.le.trans x.property.2⟩
  refine ⟨y,⟨r,rfl⟩,hd ?_⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
  change -δ < (r:ℝ) - (x:ℝ) ∧ (r:ℝ) - (x:ℝ) < δ
  constructor <;> linarith [hp.2]

lemma rationalize (S : Finset (Die n)) (t : Table n) (p : Die n → I) {b : ℝ}
    (h : b < score (p,t)) :
    ∃ p' : Die n → I, (∀ d ∈ S, ∃ r : ℚ, (p' d:ℝ) = (r:ℝ)) ∧ b < score (p',t) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,by simp,h⟩
  | @insert d S hd ih =>
    obtain ⟨q,hq,he⟩ := ih
    let f : I → ℝ := fun x => score (Function.update q d x,t)
    have hc : Continuous f := by
      have hh : Continuous (fun x : I => (Function.update q d x,t)) := by
        refine Continuous.prodMk ?_ continuous_const
        apply continuous_pi
        intro i
        by_cases hi : i = d
        · subst i; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hi]; exact continuous_const
      exact score_cont.comp hh
    have hx : b < f (q d) := by simpa [f] using he
    obtain ⟨z,hz,hb⟩ := rational_near hc hx
    refine ⟨Function.update q d z,?_,hb⟩
    intro e he
    rcases Finset.mem_insert.mp he with hde|hmem
    · subst e; rw [Function.update_self]; exact hz
    · have hne : e ≠ d := by intro ee; exact hd (ee ▸ hmem)
      rw [Function.update_of_ne hne]
      exact hq e hmem

noncomputable def cap (m : ℕ) (x : I) : ℝ :=
  max (headScore m x (pairBias x)) (tailScore m x (pairBias x))

lemma bias_mono (x y : I) (h : (x:ℝ) ≤ (y:ℝ)) : pairBias x ≤ pairBias y := by
  have hx := x.property.1
  have hy := y.property.1
  unfold pairBias
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (x:ℝ)+(y:ℝ)+(x:ℝ)*(y:ℝ) by positivity)]

lemma cap_ge (m : ℕ) (x r : I)
    (hb : headScore m r (pairBias r) = tailScore m r (pairBias r)) :
    headScore m r (pairBias r) ≤ cap m x := by
  obtain ⟨hr,hr'⟩ := r.property
  obtain ⟨hx,hx'⟩ := x.property
  have h0 : 0 ≤ pairBias r := by unfold pairBias; positivity
  have h1 : pairBias r ≤ 1 := by
    unfold pairBias
    rw [div_le_one (by positivity : 0 < 1+(r:ℝ))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ 1+2*(r:ℝ) by positivity)]
  rcases le_total (r:ℝ) (x:ℝ) with h|h
  · apply le_max_of_le_left
    unfold headScore
    exact mul_le_mul (pow_le_pow_left₀ hr h 3)
      (pow_le_pow_left₀ h0 (bias_mono r x h) m) (by positivity) (by positivity)
  · rw [hb]
    apply le_max_of_le_right
    unfold tailScore
    have e : (1-(r:ℝ))^2 * (1+2*(r:ℝ)) ≤ (1-(x:ℝ))^2 * (1+2*(x:ℝ)) := by
      have u := mul_nonneg hx (sub_nonneg.mpr hx')
      have v := mul_nonneg hr (sub_nonneg.mpr hr')
      have f := sq_nonneg ((x:ℝ)-r)
      have a := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤
        3*(x:ℝ)*(1-x)+3*(r:ℝ)*(1-r)+((x:ℝ)-r)^2 by linarith)
      linarith
    have hu := sub_nonneg.mpr h1
    exact mul_le_mul e (pow_le_pow_left₀ hu (sub_le_sub_left (bias_mono x r h) 1) m)
      (by positivity) (by positivity)

lemma cap_cont (m : ℕ) : Continuous (cap m) := by
  have h : Continuous (fun x : I => pairBias x) := by
    unfold pairBias
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro x
    have h0 := x.property.1
    positivity
  unfold cap headScore tailScore
  fun_prop

theorem rational_iff (hn : Odd n) (h5 : 5 ≤ n) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ∀ (p : Die n → I) (t : Table n), Admissible t →
      (∀ d, ∃ a : ℚ, (p d:ℝ) = (a:ℝ)) →
      ∀ x : I, (∃ b : ℚ, (x:ℝ) = (b:ℝ)) → score (p,t) ≤ cap ((n-3)/2) x := by
  obtain ⟨r,hr,hb⟩ := balanced_root ((n-3)/2) (by omega)
  let y : I := ⟨r,hr.1.le,hr.2.le⟩
  rw [monotone_iff hn h5 hr hb]
  constructor
  · intro h p t ht _ x _
    exact (h p t ht).trans (cap_ge _ x y hb)
  · intro h p t ht
    by_contra! he
    obtain ⟨q,hq,hg⟩ := rationalize Finset.univ t p he
    have e : cap ((n-3)/2) y = headScore ((n-3)/2) r (pairBias r) := by
      unfold cap
      change max (headScore _ r _) (tailScore _ r _) = _
      rw [hb,max_self]
    rw [← e] at hg
    obtain ⟨z,hz,hzz⟩ := rational_near (cap_cont _).neg (neg_lt_neg hg)
    exact (not_le.mpr (neg_lt_neg_iff.mp hzz))
      (h q t ht (fun d => hq d (Finset.mem_univ d)) z hz)

#print axioms rational_iff

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
