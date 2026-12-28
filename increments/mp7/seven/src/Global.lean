import WedgeBound
import Pareto

/-! The unconditional product and value bounds for seven players. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open MeasureTheory BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality

theorem all_measurable_product (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    27 * (128 * (probAllHeads f * probAllTails f))^2 ≤ 16 := by
  obtain ⟨p,t,ht,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 7) f hf
  have hx : 0 ≤ probAllHeads f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => (f i (fun d => u d.1)).property.1))
  have hy : 0 ≤ probAllTails f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (f i (fun d => u d.1)).property.2))
  have hh := mul_le_mul h1 h2 hy (hx.trans h1)
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg hx hy))
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 128)) 2) (by norm_num))
      (product_27 ht p)

theorem product_vs_39_50 (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) < 39/50 := by
  have h := all_measurable_product f hf
  by_contra! hn
  linarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 39/50) hn 2]

theorem all_measurable_value : 27648 * value 7 ^ 4 ≤ 1 := by
  obtain ⟨p,t,w,h⟩ := least_exists
  have he := product_27 h.admissible p
  rw [h.balancedH,h.balancedT] at he
  linarith only [he]

theorem seven_interval :
    69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧
    value 7 < 77550404925174967 / (10:ℝ)^18 := by
  refine ⟨lower_numeric,?_⟩
  by_contra! hn
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 77550404925174967/10^18 by norm_num) hn 4
  linarith only [h,all_measurable_value]

end OMA.S_matching_pennies_pairwise_shared_dice.Seven
