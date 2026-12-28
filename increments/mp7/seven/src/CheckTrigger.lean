import ExtremeResult
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Extreme.cert
#print axioms Seven.Extreme.scalar
#print axioms Seven.Extreme.omit_two
#print axioms Seven.Extreme.cap
#print axioms Seven.Extreme.limited
#print axioms Seven.Extreme.compare
#print axioms Seven.Extreme.restrict
#print axioms Seven.Extreme.trigger
#print axioms Seven.Extreme.cap_mean
#print axioms Seven.seven_light_iff
#check Seven.Extreme.cap_mean
#check Seven.seven_light_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
        Seven.AvoidBox p t → Seven.LightTips p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_light_iff hj he
