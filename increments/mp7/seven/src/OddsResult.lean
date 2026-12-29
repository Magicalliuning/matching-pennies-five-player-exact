import OddsGame
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w j : ℝ}

/-- On the open unit interval this compares the two odds ratios without division. -/
lemma Odds.ratio_iff {x y : ℝ} (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1) :
    y/(1-y) ≤ 26/25*(x/(1-x)) ↔ 25*(y-x)≤x*(1-y) := by
  rw [←mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)]
  constructor <;> intro h <;> linarith only [h]

theorem Odds.bound (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    (hc : prob (p r.f) b/(1-prob (p r.f) b) ≤
      26/25*(prob (p r.d) b/(1-prob (p r.d) b)))
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hn
  obtain ⟨s,h,k,S⟩ := OneHigh.State.build H ht ho
  obtain ⟨τ,hτ,R⟩ := Rebalance.from_game H ht hj he hn S
  obtain ⟨_,e⟩ := S.entry
  have hs := (H.interval ht hj he hn S.base e ho).2
  exact hn.not_ge (direct S hs ((ratio_iff S.base.xpos S.base.ypos).mp hc) hτ R hj he)

def SeparateOdds (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    x≤y → 26/25*(x/(1-x)) < y/(1-y)

theorem Least.separate_odds (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : SeparateOdds p t :=
  fun _ _ H ho => lt_of_not_ge fun hc => hv.not_ge (Odds.bound H ht ho hc hj he)

theorem seven_odds_iff (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → AvoidBox p t → LightTips p t →
            SeparateOdds p t → m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh hu he' hs ha hl _ =>
      (seven_light_iff hj he).mp hall p t m w h h' hn hh hu he' hs ha hl
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hj he hn) (remaining_tip h hj he hn)
      (h.narrow hj he hn) (h.hard_tips hj he hn) (h.tall_tip hj he hn)
      (h.unequal_tip hj he hn) (h.screened hj he hn) (h.avoid_box hj he hn)
      (fun _ _ H => Extreme.cap_mean H h) (h.separate_odds hj he hn))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
