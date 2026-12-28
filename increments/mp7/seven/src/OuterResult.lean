import OuterWing
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w j : ℝ}

/-- The previous two conditional trigger bounds are consequences of the
small low-mode hypothesis on this entire two-dimensional bias box. -/
theorem Outer.band_bound (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    (hx : Band (prob (p r.d) b)) (hy : Band (prob (p r.f) b))
    (ha : 400*a r t p b (!b) ≤ a r t p b b)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hn
  obtain ⟨s,h,k,S⟩ := OneHigh.State.build H ht ho
  obtain ⟨τ,hτ,R⟩ := Rebalance.from_game H ht hj he hn S
  have D : Outer.Data r t p b (prob (p r.d) b) (prob (p r.f) b) s h k τ :=
    ⟨S,hx,hy,hτ,R,ha⟩
  obtain ⟨hu,hv⟩ := D.near
  apply hn.not_ge
  apply Harmonic.band_bound H ht ho hx hy _ _ ha hj he
  · linarith only [S.ha,mul_le_mul_of_nonneg_right hu S.base.bpos.le]
  linarith only [S.hb,mul_le_mul_of_nonneg_right hv S.base.bpos.le]

def LowModeRequired (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    prob (p r.d) b≤prob (p r.f) b →
    Band (prob (p r.d) b) → Band (prob (p r.f) b) →
      a r t p b b < 400*a r t p b (!b)

theorem Least.low_required (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : LowModeRequired p t :=
  fun _ _ H ho hx hy => lt_of_not_ge fun ha =>
    hv.not_ge (Outer.band_bound H ht ho hx hy ha hj he)

theorem seven_low_iff (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → LowModeRequired p t →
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
      (h.unequal_tip hj he hn) (h.screened hj he hn) (h.low_required hj he hn))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
