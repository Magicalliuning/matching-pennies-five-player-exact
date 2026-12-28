import OuterResult
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Outer.inside
#print axioms Seven.Outer.outside
#print axioms Seven.Outer.first
#print axioms Seven.Outer.last
#print axioms Seven.Outer.Data.cost
#print axioms Seven.Outer.Data.middle
#print axioms Seven.Outer.Data.far
#print axioms Seven.Outer.Data.near
#print axioms Seven.Outer.band_bound
#print axioms Seven.Least.low_required
#print axioms Seven.seven_low_iff
#check Seven.Outer.band_bound
#check Seven.seven_low_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
        Seven.LowModeRequired p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_low_iff hj he
