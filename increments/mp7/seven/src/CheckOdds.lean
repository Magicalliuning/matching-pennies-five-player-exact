import OddsResult
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Odds.certR
#print axioms Seven.Odds.certS
#print axioms Seven.Odds.options
#print axioms Seven.Odds.Shape.high
#print axioms Seven.Odds.Shape.low
#print axioms Seven.Odds.Shape.gain_le
#print axioms Seven.Odds.Account.final
#print axioms Seven.Odds.Shape.wing
#print axioms Seven.Odds.overlap
#print axioms Seven.Odds.Shape.reduce
#print axioms Seven.Odds.Info.tilted_price
#print axioms Seven.Odds.Info.unpriced
#print axioms Seven.Odds.central_ranges
#print axioms Seven.Odds.Info.zone
#print axioms Seven.Odds.direct
#print axioms Seven.Odds.ratio_iff
#print axioms Seven.Odds.bound
#print axioms Seven.Least.separate_odds
#print axioms Seven.seven_odds_iff
#check Seven.Odds.bound
#check Seven.seven_odds_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
        Seven.AvoidBox p t → Seven.LightTips p t → Seven.SeparateOdds p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_odds_iff hj he
