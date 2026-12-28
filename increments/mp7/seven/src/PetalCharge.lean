import PetalCost
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {S U T : Team} {f v : Player → ℝ} {x y a u r z P D : ℝ} {j : Player}

def whole (S : Team) (v : Player → ℝ) := ∏ j ∈ S, v j

lemma whole_ok (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (S : Team) :
    whole S v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun j _ => (hv j).1),Finset.prod_le_one (fun j _ => (hv j).1)
    (fun j _ => (hv j).2)⟩

lemma gap_nn (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (S : Team) (j : Player) :
    0 ≤ removed S v j-whole S v := by
  by_cases hj : j ∈ S
  · rw [whole,←Finset.mul_prod_erase _ _ hj]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (whole_ok hv (S.erase j)).1 (hv j).2)
  · simp [removed,whole,Finset.erase_eq_of_notMem hj]

lemma gap_sum (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (U : Team) :
    (∑ j ∈ U, (removed U v j-whole U v)) ≤ 1-whole U v := by
  induction U using Finset.induction_on with
  | empty => simp [whole]
  | @insert j U hj ih =>
    have he : whole (insert j U) v=v j*whole U v := Finset.prod_insert hj
    have ha : removed (insert j U) v j=whole U v := by simp [removed,whole,hj]
    have hb : (∑ k ∈ U, (removed (insert j U) v k-whole (insert j U) v)) =
        v j * ∑ k ∈ U, (removed U v k-whole U v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hjk : j≠k := by rintro rfl;contradiction
      rw [removed,Finset.erase_insert_of_ne hjk,Finset.prod_insert (by simp [hj]),he,
        mul_sub,removed]
    rw [Finset.sum_insert hj,hb,ha,he]
    linarith only [mul_le_mul_of_nonneg_left ih (hv j).1,
      mul_nonneg (sub_nonneg.mpr (whole_ok hv U).2) (sub_nonneg.mpr (hv j).2)]

def charge (U : Team) (f : Player → ℝ) (z : ℝ) (j : Player) :=
  whole U f * rad z/4 + (1-z^4)*(removed U f j-whole U f)

lemma charge_nn (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (U : Team) (j : Player) : 0 ≤ charge U f z j :=
  add_nonneg (div_nonneg (mul_nonneg (whole_ok hf U).1 (rad_nn hz.1)) (by norm_num))
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)) (gap_nn hf U j))

lemma charge_total (hc : S.card=4) (hU : U ⊆ S)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∑ j ∈ S, charge U f z j ≤ fee (whole U f) z := by
  have he : ∑ j ∈ S, (removed U f j-whole U f) = ∑ j ∈ U, (removed U f j-whole U f) := by
    symm
    exact Finset.sum_subset hU (fun j _ hj => by simp [removed,whole,Finset.erase_eq_of_notMem hj])
  unfold charge fee
  rw [Finset.sum_add_distrib,←Finset.mul_sum,he,Finset.sum_const,hc]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (gap_sum hf U)
    (sub_nonneg.mpr (pow_le_one₀ (n:=4) hz.1 hz.2))]

lemma meet_fee (hj : j ∈ S) (hj' : j ∈ U)
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : v j=1-f j) :
    whole U f*(1-z^4)*whole S v ≤
      ∑ k ∈ S, charge U f z k * (removed S v k-whole S v) := by
  have h0 := Finset.single_le_sum (s:=S) (f:=fun k => charge U f z k *
    (removed S v k-whole S v)) (fun k _ => mul_nonneg (charge_nn hf hz U k) (gap_nn hv S k)) hj
  apply le_trans _ h0
  have h1 := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (div_nonneg (mul_nonneg (whole_ok hf U).1 (rad_nn hz.1))
      (show (0:ℝ)≤4 by norm_num)) :
    (1-z^4)*(removed U f j-whole U f) ≤ charge U f z j) (gap_nn hv S j)
  refine le_trans (le_of_eq ?_) h1
  unfold removed whole
  rw [←Finset.mul_prod_erase _ f hj',←Finset.mul_prod_erase _ v hj,he]
  ring

lemma miss_fee (hc : S.card=4) (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hD : 0 ≤ D) (hl : whole U f*(whole S v-z^4) ≤ D) :
    whole U f*(1-z^4)*whole S v-D ≤
      ∑ k ∈ S, charge U f z k * (removed S v k-whole S v) := by
  have hu := (whole_ok hf U).1
  obtain ⟨a,ha,he⟩ := fourth (whole_ok hv S)
  have hp := removed_lower hc (fun j _ => (hv j).1) he.symm
  rw [←he] at hl ⊢
  apply (rad_gap ha hz hu hD hl).trans
  have h1 : whole U f*rad z*(a^3-a^4) ≤
      ∑ k ∈ S, whole U f*rad z/4 * (removed S v k-a^4) := by
    rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,hc]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hu (rad_nn hz.1))]
  apply h1.trans
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right _ (he ▸ gap_nn hv S k)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2))
    (gap_nn hf U k))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
