import EqualCore

open OMA.S_matching_pennies_pairwise_shared_dice MeasureTheory

example (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) ≤ 18/25 := Seven.measurable_72 f hf
example : 69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧ value 7 ≤ 3/40 :=
  Seven.interval72
example {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : Seven.rootEq j) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ (p : Seven.Bias) (t : Seven.Tab) (m w : ℝ), Seven.CoreCases p t m w →
        Seven.Wire.ColorTips p t → Seven.NarrowTips p t m → Seven.HardTips p t →
        Seven.TallTip p t → Seven.UnequalTips p t → m ≤ j^3 * (2*j^2/(1+j))^2 :=
  Seven.seven_unequal_iff hj he
#print axioms Seven.interval72
#print axioms Seven.seven_unequal_iff
