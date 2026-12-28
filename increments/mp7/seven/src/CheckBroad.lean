import BandResult
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Seven.BandProof.certR
#print axioms Seven.BandProof.options
#print axioms Seven.BandProof.Account.no
#print axioms Seven.BandProof.Shape.high
#print axioms Seven.BandProof.Shape.low
#print axioms Seven.BandProof.Shape.height
#print axioms Seven.BandProof.Shape.gain_le
#print axioms Seven.BandProof.Shape.wing
#print axioms Seven.BandProof.overlap
#print axioms Seven.BandProof.Shape.over
#print axioms Seven.BandProof.Shape.eliminate
#print axioms Seven.BandProof.large_mode
#print axioms Seven.BandProof.ordered
#print axioms Seven.BandProof.bound
#print axioms Seven.Least.avoid_box
#print axioms Seven.seven_box_iff
#check Seven.BandProof.bound
#check Seven.seven_box_iff
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → Seven.ScreenedTips p t →
        Seven.AvoidBox p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_box_iff hj he
