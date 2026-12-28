import Extra
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extra
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p q : Bias} {A : Family} {d : Axis}

def residual (A : Family) (d : Axis) (p q : Bias) (b : Bool) :=
  avg q (fun z => avg p (raw (A z) b d.valᶜ))

lemma residual_nn (A : Family) (d : Axis) (p q : Bias) (b : Bool) :
    0 ≤ residual A d p q b :=
  avg_nonneg (fun z => avg_nonneg (fun u => raw_nn (A z) _ _ u) _) _

def copies (A : Family) (d : Axis) : Family := fun z => copyAt (A z) d

lemma copies_private (h : Private A) (d : Axis) : Private (copies A d) := by
  intro e x y he i hi
  funext u
  unfold copies copyAt
  rw [h e _ _ he i hi]

lemma copy_identity (A : Family) (d : Axis) (p q : Bias) (b : Bool) (r : I) :
    outcome (copies A d) (Function.update p d r) q b =
      prob r b * residual A d p q b := by
  simp only [outcome,copies,copy_pay,residual,avg_left]

theorem joint_guard (h : Private A) (d : Axis) (p q : Bias) (b : Bool) :
    residual A d p q b * residual A d p q (!b) ≤
      value 7 * (residual A d p q b + residual A d p q (!b)) := by
  have hh (r : I) := ceiling (copies A d) (Function.update p d r) q (copies_private h d)
  simp only [copy_identity] at hh
  have he := no_margin (residual_nn A d p q true) (residual_nn A d p q false) hh
  cases b
  · rw [mul_comm (residual _ _ _ _ _),add_comm]
    exact he
  · exact he

lemma guard_mono {A B C D v : ℝ} (hv : 0 ≤ v)
    (h : A*B ≤ v*(A+B)) (h1 : C ≤ A) (h2 : D ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) : (D-v)*C ≤ v*D := by
  rcases le_total D v with hh|hh
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hc) (mul_nonneg hv hd)
  rcases le_total C v with hg|hg
  · linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hh),sq_nonneg v]
  linarith only [h,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hg.trans h1))]

lemma joint_restriction (h : Private A) {b : Bool} {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (residual A d p q b))
    (hy : y ∈ Set.Icc (0:ℝ) (residual A d p q (!b))) :
    (y-value 7)*x ≤ value 7*y :=
  guard_mono (le_trans (by norm_num [Vlo]) lower_numeric.le)
    (joint_guard h d p q b) hx.2 hy.2 hx.1 hy.1

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extra
