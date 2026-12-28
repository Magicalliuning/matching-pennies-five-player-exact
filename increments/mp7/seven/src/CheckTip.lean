import TipTest
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Rebalance.improve
#print axioms Seven.Rebalance.trials_iff
#print axioms Seven.Rebalance.necessary
#print axioms Seven.Rebalance.from_game
#print axioms Seven.seven_screened_iff
#check Seven.seven_screened_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
          m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_screened_iff hj he
