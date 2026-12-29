import QuarticSplit

/-! The full seven-player measurable game, including private
randomness and all twenty-one shared input coordinates. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section

theorem product_715 {t : Tab} (ht : Admissible t) (p : Bias) :
    128*(headPoly p t*tailPoly p t)≤143/200 := by
  by_contra! hh
  have h : Rising p t := hh
  have hk := Quartic.two_duos ht (h.two ht)
  exact hk.not_ge (le_trans (by norm_num : (697/1000:ℝ)≤143/200) h.le)

theorem measurable_715 (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) ≤ 143/200 := by
  obtain ⟨p,t,ht,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 7) f hf
  have hx : 0 ≤ probAllHeads f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => (f i (fun d => u d.1)).property.1))
  have hy : 0 ≤ probAllTails f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (f i (fun d => u d.1)).property.2))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hy (hx.trans h1))
    (by norm_num : (0:ℝ) ≤ 128)).trans (product_715 ht p)

theorem value_715 : value 7 < 747392/10000000 := by
  obtain ⟨p,t,w,h⟩ := least_exists
  have he := product_715 h.admissible p
  rw [h.balancedH,h.balancedT] at he
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 747392/10000000)
  linarith only [he]

theorem interval715 :
    69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧ value 7 < 747392/10000000 :=
  ⟨lower_numeric,value_715⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
