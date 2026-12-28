import HarmonicBox
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w j : ℝ}

/-- Sufficient conditions stated only in terms of the two spoke probabilities
and observable masses of the two modes. No structure on the four outsiders. -/
theorem Harmonic.band_bound (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    (hx : Band (prob (p r.d) b)) (hy : Band (prob (p r.f) b))
    (hu : 19*back t p b r.teamᶜ ≤ 20*u r t p b b)
    (hv : 19*back t p b r.teamᶜ ≤ 20*v r t p b b)
    (ha : 400*a r t p b (!b) ≤ a r t p b b)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hn
  obtain ⟨s,h,k,S⟩ := OneHigh.State.build H ht ho
  obtain ⟨τ,hτ,R⟩ := Rebalance.from_game H ht hj he hn S
  have hp := S.base.apos.trans S.above
  have hh : h ∈ Set.Icc (19/20:ℝ) 1 := by
    refine ⟨le_of_mul_le_mul_right ?_ S.base.bpos,S.extreme.2.2.1⟩
    linarith only [hu,S.ha]
  have hk : k ∈ Set.Icc (19/20:ℝ) 1 := by
    refine ⟨le_of_mul_le_mul_right ?_ S.base.bpos,S.extreme.2.2.2⟩
    linarith only [hv,S.hb]
  let q := Real.sqrt (a r t p b (!b)/a r t p b b)
  have hlow : 0≤a r t p b (!b) := by
    have g := mode r S.adm b (!b)
    exact avg_nonneg (fun z => mul_nonneg
      (mul_nonneg (g.gx.range z).1 (g.gy.range z).1) (raw_nn _ _ _ z)) _
  have hr : a r t p b (!b)=q^2*a r t p b b := by
    unfold q
    rw [Real.sq_sqrt (div_nonneg hlow hp.le),div_mul_cancel₀ _ hp.ne']
  have hq : q∈Set.Icc (0:ℝ) (1/20) := by
    refine ⟨Real.sqrt_nonneg _,le_of_sq_le_sq ?_ (by norm_num)⟩
    apply le_of_mul_le_mul_right _ hp
    linarith only [hr,ha]
  let B := back t p b r.teamᶜ
  let c := (u r t p b (!b)+v r t p b (!b))/(2*B)
  have hB : 0<B := S.base.bpos
  have hc : u r t p b (!b)+v r t p b (!b)=2*c*B := by unfold c;field_simp
  obtain ⟨hc0,hcost⟩ := Harmonic.low_cost S hr hc
  have h0 := mul_nonneg (mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) hx.open01.1)
    (sub_pos.mpr hy.open01.2)).le hc0
  have hZ := Harmonic.box hx hy S.base.range hh hk hq R
    (le_trans (le_add_of_nonneg_right h0) hcost)
  exact hn.not_ge (Harmonic.exclude S hτ R hq.1 hr hZ hj he)

def OutsideBand (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    prob (p r.d) b≤prob (p r.f) b →
    Band (prob (p r.d) b) → Band (prob (p r.f) b) →
    19*back t p b r.teamᶜ ≤ 20*u r t p b b →
    19*back t p b r.teamᶜ ≤ 20*v r t p b b →
    a r t p b b < 400*a r t p b (!b)

theorem Least.outside_band (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : OutsideBand p t :=
  fun _ _ H ho hx hy hu hk => lt_of_not_ge fun ha =>
    hv.not_ge (Harmonic.band_bound H ht ho hx hy hu hk ha hj he)

theorem seven_band_iff (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → OutsideBand p t →
            m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh hu he' hs _ =>
      (seven_screened_iff hj he).mp hall p t m w h h' hn hh hu he' hs
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hj he hn) (remaining_tip h hj he hn)
      (h.narrow hj he hn) (h.hard_tips hj he hn) (h.tall_tip hj he hn)
      (h.unequal_tip hj he hn) (h.screened hj he hn) (h.outside_band hj he hn))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
