import Rebalance
import MomentBound

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Rebalance
noncomputable section

variable {x y z h k P J : ℝ}

/-- Unanimous opposite colour after keeping only the high gates.
The common exterior probability has been divided out. -/
def tail (h k x y z : ℝ) : ℝ :=
  1-x*y-x*(1-y)*z*h-y*(1-x)*z*k

def trials (P J h k : ℝ) : Prop :=
  ∀ X Y Z : ℝ, X ∈ Set.Ioo (0:ℝ) 1 → Y ∈ Set.Ioo (0:ℝ) 1 →
    Z ∈ Set.Ioo (0:ℝ) 1 → X*Y*Z = P → tail h k X Y Z < J

/-- The three-variable test collapses to one strict polynomial inequality
whenever the balanced replacement has interior biases. -/
theorem trials_iff (hh : h ∈ Set.Ioc (0:ℝ) 1) (hk : k ∈ Set.Ioc (0:ℝ) 1)
    (hp : 0 < P) (hi : P < h*k) (hj : J ≤ 1) :
    trials P J h k ↔ (1-J+P*(h+k))^3 < 27*P^2*h*k := by
  have hhk := mul_pos hh.1 hk.1
  constructor
  · intro H
    let z := cr (P/(h*k))
    have hc : z^3=P/(h*k) := cr_cube (div_pos hp hhk).le
    have hz0 : 0 < z := by
      apply lt_of_pow_lt_pow_left₀ 3 (cr_nonneg (div_pos hp hhk).le)
      rw [zero_pow (by decide : 3 ≠ 0),hc]
      exact div_pos hp hhk
    have hz : z ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨hz0,lt_of_pow_lt_pow_left₀ 3 zero_le_one (by rw [hc,one_pow];exact (div_lt_one hhk).mpr hi)⟩
    have he : z^3*(h*k)=P := by rw [hc,div_mul_cancel₀ _ hhk.ne']
    have ht := H (k*z) (h*z) z
      ⟨mul_pos hk.1 hz.1,(mul_le_of_le_one_left hz.1.le hk.2).trans_lt hz.2⟩
      ⟨mul_pos hh.1 hz.1,(mul_le_of_le_one_left hz.1.le hh.2).trans_lt hz.2⟩
      hz (by rw [←he];ring)
    have hw : 1-J+P*(h+k)<3*h*k*z^2 := by
      unfold tail at ht
      rw [←he]
      linarith only [ht]
    have hu := pow_lt_pow_left₀ hw
      (add_nonneg (sub_nonneg.mpr hj) (mul_pos hp (add_pos hh.1 hk.1)).le)
      (by decide : 3 ≠ 0)
    refine hu.trans_eq ?_
    rw [←he];ring
  intro he X Y Z hx hy hz eq
  have hm := cube_amgm (mul_pos hx.1 hy.1).le (mul_pos (mul_pos hx.1 hz.1) hh.1).le
    (mul_pos (mul_pos hy.1 hz.1) hk.1).le
    (s:=cr (P^2*h*k)) (by
      rw [cr_cube (mul_nonneg (mul_nonneg (sq_nonneg P) hh.1.le) hk.1.le),←eq]
      exact le_of_eq (by ring))
  have hlt : 1-J+P*(h+k) < 3*cr (P^2*h*k) := by
    have hn := cr_nonneg (mul_nonneg (mul_nonneg (sq_nonneg P) hh.1.le) hk.1.le)
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [mul_pow,cr_cube (mul_nonneg (mul_nonneg (sq_nonneg P) hh.1.le) hk.1.le)]
    linarith only [he]
  unfold tail
  rw [←eq] at hlt hm
  linarith only [hlt,hm]

/-- Three quantitative tests valid even outside the interior regime. -/
theorem necessary (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hk : k ∈ Set.Ioc (0:ℝ) 1) (ho : x ≤ y) (H : trials (x*y*z) J h k) :
    z*(1-y)*(y*k-x*h)^2 < J-tail h k x y z ∧
    x*(1-max y z)*(z*h-y)^2 < J-tail h k x y z ∧
    y*(1-max x z)*(z*k-x)^2 < J-tail h k x y z := by
  have hu : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨A,B,ha,hb,he,hw⟩ := improve hx hy hh hk ho le_rfl hy.2
    have ht := H A B z ha hb hz (by rw [he])
    unfold tail at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left hw hz.1.le,he,
      congrArg (fun d => d*z*(h+k)) he]
  · obtain ⟨A,B,ha,hb,he,hw⟩ := improve hy hz hu hh (le_max_left _ _) (le_max_right _ _)
      (max_lt hy.2 hz.2)
    have ht := H x A B hx ha hb (by rw [mul_assoc,he,mul_assoc])
    unfold tail at ht ⊢
    linarith only [ht,mul_le_mul_of_nonneg_left hw hx.1.le,
      congrArg (fun d => d*(x*(h+k)-k)) he]
  obtain ⟨A,B,ha,hb,he,hw⟩ := improve hx hz hu hk (le_max_left _ _) (le_max_right _ _)
    (max_lt hx.2 hz.2)
  have ht := H A y B ha hy hb (by rw [mul_right_comm,he,mul_right_comm])
  unfold tail at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_left hw hy.1.le,
    congrArg (fun d => d*(y*(h+k)-h)) he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Rebalance
