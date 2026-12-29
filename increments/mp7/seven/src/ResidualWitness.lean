import ResidualNet
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {j w : ℝ}

def Counter (j : ℝ) := ∃ (p : Bias) (g : Choices) (w : ℝ),
    Network p (table g) w ∧ headScore 2 j (pairBias j)<headPoly p (table g)

/-- The profile itself is explicit, coordinate by coordinate. -/
theorem realize (N : Network p t w) :
    (∀ i, Measurable (bprofile p t i)) ∧
    probAllHeads (bprofile p t)=headPoly p t ∧
    probAllTails (bprofile p t)=headPoly p t :=
  ⟨bprofile_meas p t,head_eq p t,(tail_eq p t).trans N.corner.2.2.1⟩

theorem lift (hc : Counter j) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  obtain ⟨p,g,w,N,hg⟩ := hc
  obtain ⟨hm,hH,hT⟩ := realize N
  exact ⟨bprofile p (table g),hm,by rwa [hH,hT,min_self]⟩

theorem extract (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (f : Profile 7) (hf : ∀ i, Measurable (f i))
    (hh : headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f)) : Counter j := by
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  exact ⟨p,g,w,by rw [hg];exact of_least H hj he hv,by rwa [hg,H.balancedH]⟩

theorem counter_iff (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    Counter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  refine ⟨lift,?_⟩
  rintro ⟨f,hf,h⟩
  exact extract hj he f hf h

theorem residual_iff (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔ ¬Counter j := by
  rw [seven_iff hj he,counter_iff hj he]
  push Not
  rfl

theorem seven_iff_no_witness :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ Counter j := by
  constructor
  · rintro hl ⟨j,hj,he,hc⟩
    exact (residual_iff hj he).mp hl hc
  intro hn
  obtain ⟨j,hj,he⟩ := root_exists
  exact (residual_iff hj he).mpr fun hc => hn ⟨j,hj,he,hc⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
