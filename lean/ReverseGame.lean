import UniformGap

/-! If the Devil announces a mixed action first, the best team response
can be chosen constant. This reversed game has value one half. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Reverse
open MeasureTheory Rigidity Pareto
variable {n : ℕ}
noncomputable section

theorem total (hn : 2 ≤ n) (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    probAllHeads f + probAllTails f ≤ 1 := by
  obtain ⟨p,t,ht,hH,hT⟩ := dominate hn f hf
  apply (add_le_add hH hT).trans
  apply le_trans _ (avg_one p).le
  unfold avg headPoly tailPoly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mass_good p z)
  let i : Fin n := ⟨0,by omega⟩
  rcases ht.2 i (fun e => z e.1) with h | h
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; simp),zero_add]
    exact (unit_prod (fun j => show 1 - (t j (fun d => z d.1) : ℝ) ∈ Set.Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr (t j _).property.2,sub_le_self _ (t j _).property.1⟩)).2
  · have hz : (∏ j, (1 - (t j (fun d => z d.1) : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; simp)
    rw [hz,add_zero]
    exact (unit_prod (fun j => (t j (fun d => z d.1)).property)).2

def scores (n : ℕ) (w : ℝ) : Set ℝ :=
  {z | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
    z = w * probAllHeads f + (1-w) * probAllTails f}

theorem best_response (hn : 2 ≤ n) (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (scores n w) (max w (1-w)) := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hp : 0 < n := by omega
  constructor
  · rcases le_total w (1-w) with h|h
    · refine ⟨fun _ _ => 0,fun _ => measurable_const,?_⟩
      rw [max_eq_right h]
      simp [probAllHeads,probAllTails,zero_pow hp.ne']
    · refine ⟨fun _ _ => 1,fun _ => measurable_const,?_⟩
      rw [max_eq_left h]
      simp [probAllHeads,probAllTails,zero_pow hp.ne']
  · rintro _ ⟨f,hf,rfl⟩
    have h := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left w (1-w)) (heads_nonneg f))
      (mul_le_mul_of_nonneg_right (le_max_right w (1-w)) (tails_nonneg f))
    rw [← mul_add] at h
    exact h.trans (mul_le_of_le_one_right (hw.1.trans (le_max_left _ _)) (total hn f hf))

theorem reverse_minimax (hn : 2 ≤ n) :
    IsLeast {v : ℝ | ∃ w ∈ Set.Icc (0:ℝ) 1, IsGreatest (scores n w) v} (1/2) := by
  constructor
  · refine ⟨1/2,by constructor <;> norm_num,?_⟩
    have hh := best_response hn (1/2) (by constructor <;> norm_num)
    rwa [show (1:ℝ)-1/2=1/2 by norm_num,max_self] at hh
  · rintro v ⟨w,hw,hv⟩
    rw [hv.unique (best_response hn w hw)]
    linarith only [le_max_left w (1-w),le_max_right w (1-w)]

theorem strict_order_gap (hn : 2 ≤ n) (ho : Odd n) : value n < 1/2 := by
  apply (value_strict_of_odd ho hn).trans_le
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,pow_le_pow_of_le_one (by norm_num) (by norm_num) hn⟩

#print axioms best_response
#print axioms reverse_minimax
#print axioms strict_order_gap
end
end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction.Reverse
