import HarmonicResult
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.Harmonic.nested_fee
#print axioms Seven.Harmonic.tilted_fee
#print axioms Seven.Harmonic.line
#print axioms Seven.Harmonic.close
#print axioms Seven.Harmonic.tilted
#print axioms Seven.Harmonic.low_cost
#print axioms Seven.Harmonic.exclude
#print axioms Seven.Harmonic.box
#print axioms Seven.Harmonic.band_bound
#print axioms Seven.Least.outside_band
#print axioms Seven.seven_band_iff
#check Seven.Harmonic.band_bound
#check Seven.seven_band_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
        Seven.OutsideBand p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_band_iff hj he
