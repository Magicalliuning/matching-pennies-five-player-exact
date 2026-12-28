import Clipping
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {F : Local 7} {d : Axis} {y : Load} {r : ℝ}

def limited (F : Local 7) (y : Load) : Local 7 :=
  fun i x => min (F i x) (max 0 (y i))

lemma limited_valid (hF : Valid F) (y : Load) : Valid (limited F y) := by
  refine ⟨fun i x => ⟨le_min (hF.bound i x).1 (le_max_left _ _),
    (min_le_left _ _).trans (hF.bound i x).2⟩,?_⟩
  intro i x z he
  unfold limited
  rw [hF.seen i x z he]

theorem cap_guard (hF : Valid F) (p : Bias) (d : Axis) (h : Rates d.valᶜ y r) :
    let A := joint p d.valᶜ (boosted F y) * r
    let B := joint p d.valᶜ (opposite (limited F y))
    A*B ≤ value 7*(A+B) := by
  obtain ⟨hr,hr1,hy,h2⟩ := h
  obtain ⟨q,hq,hq'⟩ := feasible y (fun i hi => hr.trans_le (hy i hi).1)
    (fun i hi => (hy i hi).2) hr hr1 (fun i hi => (hy i hi).1) h2
  have hb := boosted_valid hF y
  have hl := limited_valid hF y
  have he (i : Player) (hi : i ∈ d.valᶜ) (x : Roll) :
      boosted F y i x * marginal q network i ≤ limited F y i x := by
    rw [marginal_rate]
    refine (mul_le_mul_of_nonneg_left (hq' _ hi) (hb.bound i x).1).trans ?_
    exact le_min (clip_mul (hF.bound i x).1)
      ((mul_le_of_le_one_left (hr.trans_le (hy i hi).1).le (hb.bound i x).2).trans (le_max_right _ _))
  have hx : 0 ≤ joint p d.valᶜ (boosted F y) := joint_nn hb p _
  let W := Extra.network hb network_valid true
  have h1 : joint p d.valᶜ (boosted F y)*r ≤ Extra.residual W d p q true := by
    unfold W
    rw [Extra.network_on]
    exact mul_le_mul_of_nonneg_left (hq.trans (total_joint _ _)) hx
  have hg := Extra.joint_restriction (Extra.network_private hb network_valid true)
    ⟨mul_nonneg hx hr.le,h1⟩
    ⟨joint_nn (valid_opposite hl) _ _,Extra.network_off hb network_valid hl true p q d
       (fun i _ => network_mono i) he⟩
  dsimp only
  linarith only [hg]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
