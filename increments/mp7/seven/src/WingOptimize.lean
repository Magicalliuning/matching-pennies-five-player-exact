import PoolTrial
import MomentBound

/-! Exact elimination of the two free biases of a pooled triangle.
P is the required positive mass as a fraction of the positive gate mass.
J and c are the target and the gate mass relative to exterior negative mass. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
noncomputable section
variable {A B P J c s z v : ℝ}

def Test (P J c : ℝ) : Prop :=
  if c ≤ P then (1-P)*(1-c) ≤ J
  else (1-J+P*(1+c))^3 ≤ 27*P^2*c

lemma shade_scale (B c s z : ℝ) :
    shade B (c*B) s z=shade 1 c s z*B := by unfold shade;ring

lemma optimum (hp : P∈Set.Ioo (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (hj : J≤1) :
    Test P J c ↔ ∀ s∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Ico (0:ℝ) 1,
      s^2*z=P → shade 1 c s z ≤ J := by
  unfold Test
  split
  · next h =>
    constructor
    · intro ht s hs z hz he
      have hx : c*(1-s^2)≤P*(1-s^2) :=
        mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2))
      rw [←he] at ht hx
      unfold shade
      have hh := mul_nonneg (mul_nonneg hs.1 hz.1)
        (mul_nonneg (sq_nonneg (1-s)) (show 0≤2+s by linarith only [hs.1]))
      linarith only [ht,hx,hh]
    intro H
    have he := H 1 ⟨zero_le_one,le_rfl⟩ P ⟨hp.1.le,hp.2⟩ (by ring)
    unfold shade at he
    linarith only [he]
  next h =>
    have hpc := lt_of_not_ge h
    have h0 := hp.1
    have hc0 := h0.trans hpc
    constructor
    · intro ht s hs z hz he
      have hm := cube_amgm (mul_nonneg hs.1 hz.1) (mul_nonneg hs.1 hz.1)
        (mul_nonneg (sq_nonneg s) hc.1) (s:=(1-J+P*(1+c))/3) (by
          rw [←he] at ht ⊢
          linarith only [ht])
      rw [←he] at hm
      unfold shade
      linarith only [hm]
    intro H
    let a := cr (P/c)
    have ha : a^3=P/c := cr_cube (div_pos h0 hc0).le
    have ha0 : 0≤a := cr_nonneg (div_pos h0 hc0).le
    have ha1 : a<1 := lt_of_pow_lt_pow_left₀ 3 zero_le_one
      (by rw [ha,one_pow]; exact (div_lt_one hc0).mpr hpc)
    have he : a^3*c=P := by rw [ha,div_mul_cancel₀ _ hc0.ne']
    have ht := H a ⟨ha0,ha1.le⟩ (a*c)
      ⟨mul_nonneg ha0 hc.1,(mul_le_of_le_one_right ha0 hc.2).trans_lt ha1⟩
      (by linarith only [he])
    have hu : 1-J+P*(1+c)≤3*a^2*c := by
      unfold shade at ht
      rw [←he]
      linarith only [ht]
    have hb := pow_le_pow_left₀ (add_nonneg (sub_nonneg.mpr hj)
      (mul_nonneg hp.1.le (by positivity))) hu 3
    refine hb.trans_eq ?_
    rw [←he]
    ring

lemma decreasing (hc : c∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1)
    {z' : ℝ} (hz : z'≤z) :
    shade 1 c s z≤shade 1 c s z' := by
  have h0 : 0 ≤ 2*s-s^2-s^2*c := by
    linarith only [mul_le_of_le_one_right (sq_nonneg s) hc.2,
      mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  unfold shade
  linarith only [mul_nonneg (sub_nonneg.mpr hz) h0]

theorem test_iff (hp : P∈Set.Ioo (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (hj : J≤1) (hb : 0<B) (hv : 0<v) (ha : P*A=v) (he : J*B=v) :
    Test P J c ↔ ∀ s∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1,
      min (s^2*z*A) (shade B (c*B) s z) ≤ v := by
  rw [optimum hp hc hj]
  constructor
  · intro H s hs z hz
    rcases le_or_gt (s^2*z*A) v with h|h
    · exact min_le_of_left_le h
    apply min_le_of_right_le
    have ha0 : 0<A := pos_of_mul_pos_right (hv.trans_eq ha.symm) hp.1.le
    have hf : P<s^2*z := lt_of_mul_lt_mul_right (ha.trans_lt h) ha0.le
    have hs0 : 0<s^2 := pos_of_mul_pos_left (hp.1.trans hf) hz.1
    have hq := (div_lt_iff₀ hs0).mpr (show P<z*s^2 by rwa [mul_comm z])
    have hk := H s hs (P/s^2) ⟨div_nonneg hp.1.le hs0.le,hq.trans_le hz.2⟩
      (mul_div_cancel₀ P hs0.ne')
    rw [shade_scale,←he]
    exact mul_le_mul_of_nonneg_right ((decreasing hc hs hq.le).trans hk) hb.le
  intro H s hs z hz hz'
  have h := shade_tight hz hv (by rw [hz',ha] : s^2*z*A=v) (H s hs)
  rw [shade_scale,←he] at h
  exact le_of_mul_le_mul_right h hb

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
