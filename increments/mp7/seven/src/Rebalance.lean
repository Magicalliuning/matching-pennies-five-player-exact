import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Rebalance

variable {a b u v M : ℝ}

/-- A product-preserving adjustment. It works even when the minimizer without
the upper bounds exceeds one. Both new probabilities remain interior. -/
theorem improve (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (ham : a ≤ M) (hbm : b ≤ M) (hm : M < 1) :
    ∃ A B : ℝ, A ∈ Set.Ioo (0:ℝ) 1 ∧ B ∈ Set.Ioo (0:ℝ) 1 ∧ A*B = a*b ∧
      A*u+B*v+(1-M)*(b*v-a*u)^2 ≤ a*u+b*v := by
  have hp := ha.1.trans_le ham
  have hq := sub_pos.mpr hm
  have hu0 := mul_nonneg ha.1.le hu.1.le
  have hu1 := (mul_le_of_le_one_right ha.1.le hu.2).trans ham
  have hv1 := (mul_le_of_le_one_right hb.1.le hv.2).trans hbm
  let t := M+(1-M)*(b*v-a*u)
  have hl : b*M<t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hu1 hq.le,
      mul_le_mul_of_nonneg_right hbm hp.le,mul_pos hq (mul_pos hb.1 hv.1)]
  have ht : 0<t := (mul_pos hb.1 hp).trans hl
  have h1 : t<1 := by
    unfold t
    linarith only [mul_lt_mul_of_pos_left (hv1.trans_lt hm) hq,mul_nonneg hq.le hu0]
  have hw : 0≤M-(1-M)*(a*u)-M*(b*v) := by
    linarith only [mul_le_mul_of_nonneg_left hu1 hq.le,mul_le_mul_of_nonneg_left hv1 hp.le]
  refine ⟨a*t/M,b*M/t,⟨div_pos (mul_pos ha.1 ht) hp,
    (div_lt_one hp).mpr ((mul_lt_of_lt_one_right ha.1 h1).trans_le ham)⟩,
    ⟨div_pos (mul_pos hb.1 hp) ht,(div_lt_one ht).mpr hl⟩,by field_simp,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hp ht)
  have hmt : M*t*(a*t/M*u+b*M/t*v+(1-M)*(b*v-a*u)^2) =
      a*u*t^2+b*v*M^2+M*t*(1-M)*(b*v-a*u)^2 := by field_simp
  rw [hmt]
  unfold t
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (1-M)) (sq_nonneg (b*v-a*u))) hw]

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Rebalance
