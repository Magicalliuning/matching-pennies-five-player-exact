import ForkBound

/-! The full seven-player measurable game, including private
randomness and all twenty-one shared input coordinates. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section

theorem measurable_1439 (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) ≤ 1439/2000 := by
  obtain ⟨p,t,ht,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 7) f hf
  have hx : 0 ≤ probAllHeads f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => (f i (fun d => u d.1)).property.1))
  have hy : 0 ≤ probAllTails f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (f i (fun d => u d.1)).property.2))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hy (hx.trans h1))
    (by norm_num : (0:ℝ) ≤ 128)).trans (product_1439 ht p)

theorem value_1439 : value 7 < 74974/1000000 := by
  obtain ⟨p,t,w,h⟩ := least_exists
  have he := product_1439 h.admissible p
  rw [h.balancedH,h.balancedT] at he
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 74974/1000000)
  linarith only [he]

theorem interval1439 :
    69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧ value 7 < 74974/1000000 :=
  ⟨lower_numeric,value_1439⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
