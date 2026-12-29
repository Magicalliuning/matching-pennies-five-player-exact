import ClashPin

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

def PinCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧ Clash.Guards p (table g) ∧
    headScore 2 j (pairBias j)<headPoly p (table g)

theorem pin_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    PinCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hn,_,_,_,hg⟩
    exact lift ⟨p,g,w,hn.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  have h0 : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  refine ⟨p,g,w,?_⟩
  rw [hg,H.balancedH]
  exact ⟨screened H hj he hv,(Pool.allCuts_iff h0).mpr (Pool.necessary p t),arms H,Clash.guards H,hv⟩

theorem seven_pin_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ PinCounter j := by
  rw [seven_arm_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(pin_iff hj he).mpr ((arm_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(arm_iff hj he).mpr ((pin_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
