import SquareCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {j w : ℝ}

/-- Exclude common-colour four-cycles, retaining every earlier local test. -/
def Filtered (p : Bias) (t : Tab) (w : ℝ) :=
  Network p t w ∧ ∀ b, SquareCount.Thin (prior (SquareCount.forced p t b)) ∧
    (SquareCount.forced p t b).card≤9

def FilteredCounter (j : ℝ) := ∃ (p : Bias) (g : Choices) (w : ℝ),
    Filtered p (table g) w ∧ headScore 2 j (pairBias j)<headPoly p (table g)

theorem square_extract (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (f : Profile 7) (hf : ∀ i, Measurable (f i))
    (hh : headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f)) :
    FilteredCounter j := by
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  refine ⟨p,g,w,?_,by rwa [hg,H.balancedH]⟩
  rw [hg]
  exact ⟨of_least H hj he hv,fun b => ⟨SquareCount.thin H b,SquareCount.forced_card H b⟩⟩

theorem square_iff (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    FilteredCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hN,hg⟩
    exact lift ⟨p,g,w,hN.1,hg⟩
  rintro ⟨f,hf,h⟩
  exact square_extract hj he f hf h

theorem seven_no_square_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ FilteredCounter j := by
  rw [seven_iff_no_witness]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(square_iff hj he).mpr (lift hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(counter_iff hj he).mpr ((square_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
