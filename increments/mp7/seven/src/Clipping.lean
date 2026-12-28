import FreeCases

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {d : Axis}

def Rates (S : Team) (y : Load) (r : ℝ) :=
  0 < r ∧ r ≤ 1 ∧ (∀ i ∈ S, y i ∈ Set.Icc r 1) ∧ r^2 ≤ ∏ i ∈ S, y i

def clippedMass (t : Tab) (p : Bias) (b : Bool) (d : Axis) (y : Load) :=
  joint p d.valᶜ (boosted (screen t p b d.valᶜ) y)

theorem clipping (ht : Least p t (value 7) w) (d : Axis) (b : Bool)
    {y : Load} {r : ℝ} (hr : Rates d.valᶜ y r) :
    (avg p (raw t (!b) d.valᶜ)-value 7) * (clippedMass t p b d y * r) ≤
      value 7 * avg p (raw t (!b) d.valᶜ) := by
  obtain ⟨hr,hr1,hy,h2⟩ := hr
  obtain ⟨q,hq,hq'⟩ := feasible y (fun i hi => hr.trans_le (hy i hi).1)
    (fun i hi => (hy i hi).2) hr hr1 (fun i hi => (hy i hi).1) h2
  have hs := screen_valid t p b d.valᶜ
  have hb := boosted_valid hs y
  have h0 : 0 ≤ avg p (raw t (!b) d.valᶜ)-value 7 := by
    have hh : winMass t (!b) p = value 7 := by cases b;exact ht.balancedH;exact ht.balancedT
    rw [←hh]
    exact sub_nonneg.mpr (avg_mono _ (win_le_raw t (!b) d.valᶜ))
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hq.trans (total_joint q d.valᶜ)) (joint_nn hb _ _)) h0)
    (screen_guard t p q b d hb network_valid (fun i _ => network_mono i) ?_)
  intro i hi x
  rw [marginal_rate]
  exact (mul_le_mul_of_nonneg_left (hq' _ hi) (hb.bound i x).1).trans (clip_mul (hs.bound i x).1)

theorem clipping_forced (ht : Least p t (value 7) w) (hl : d ∈ live p)
    (hf : Forces t p d b) {y : Load} {r : ℝ} (hr : Rates d.valᶜ y r) :
    side w b * (clippedMass t p b d y * r) ≤ value 7 := by
  have hu := clipping ht d b hr
  have he := hf.cost hl ht
  have hx : 0 < avg p (raw t (!b) d.valᶜ) :=
    pos_of_mul_pos_right ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq he.symm)
      (by rw [←side_inv];exact (side_pos ht.weight _).le)
  apply le_of_mul_le_mul_right _ hx
  linarith only [hu,congrArg (fun x => x*(clippedMass t p b d y * r)) he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
