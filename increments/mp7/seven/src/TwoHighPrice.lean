import DegreeThree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n u v' h k l D K M w : ℝ}

def scale (u : ℝ) := max (3+5*u^2) (8*u)
lemma scale_pos (u : ℝ) : 0<scale u :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma scale_last (hu : u∈Set.Icc (0:ℝ) 1) : (3-2*u)*scale u ≤ 9 := by
  rw [scale,mul_max_of_nonneg _ _ (by linarith [hu.2]),max_le_iff]
  constructor
  · linarith only [hu.1,mul_nonneg hu.1 (sq_nonneg (4*u-3))]
  linarith only [sq_nonneg (4*u-3)]

lemma middle_small (hu : 0≤u) (he : u<3/5) :
    (1-u)*((3+u)*(3+5*u^2))^2 ≤ 81*(1+u) := by
  obtain ⟨z,hz,h⟩ := Wedge.rescale hu he
  rw [h,←sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma scale_middle (hu : u∈Set.Icc (0:ℝ) 1) :
    ((3-2*u-u^2)*scale u)^2 ≤ (1-u^2)*9^2 := by
  rcases lt_or_ge u (3/5) with he|he
  · have hh : 8*u≤3+5*u^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hu.2)]
    rw [scale,max_eq_left hh]
    linarith only [mul_le_mul_of_nonneg_left (middle_small hu.1 he) (sub_nonneg.mpr hu.2)]
  have hh : (3-2*u-u^2)^2 ≤ (1-u^2)*(3-2*u)^2 := by
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2))
      (sub_nonneg.mpr he)]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (by linarith [hu.2]) (scale_pos u).le) (scale_last hu) 2)
    (sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2))

lemma budget_three (hm : m∈Set.Icc (0:ℝ) 1) (hn : n∈Set.Icc (0:ℝ) 1)
    (hu : u∈Set.Icc (0:ℝ) 1) (he : u^2=m*n) :
    let a := (1-m)*(1-n)
    let c := 3-m-n
    (3*a)^2 ≤ a*(9/scale u)^2 ∧ (c-m*n)^2 ≤ (1-m*n)*(9/scale u)^2 ∧
      c^2≤1*(9/scale u)^2 := by
  have hz : 2*u ≤ m+n :=
    le_of_sq_le_sq (by linarith only [he,sq_nonneg (m-n)]) (add_nonneg hm.1 hn.1)
  have hk := scale_pos u
  have a0 := mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hn.2)
  have h1 : 3*(1-u)≤9/scale u :=
    (le_div_iff₀ hk).mpr ((mul_le_mul_of_nonneg_right
      (by linarith only [hu.1] : 3*(1-u)≤3-2*u) hk.le).trans (scale_last hu))
  have h2 : (3-m-n-m*n)*scale u≤(3-2*u-u^2)*scale u :=
    mul_le_mul_of_nonneg_right (by linarith only [hz,he]) hk.le
  have h3 : 3-m-n≤9/scale u :=
    (le_div_iff₀ hk).mpr ((mul_le_mul_of_nonneg_right (by linarith only [hz] :
      3-m-n≤3-2*u) hk.le).trans (scale_last hu))
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have ht : 9*((1-m)*(1-n))≤(9/scale u)^2 := by
      linarith only [pow_le_pow_left₀ (show 0≤3*(1-u) by linarith only [hu.2]) h1 2,hz,he]
    linarith only [mul_le_mul_of_nonneg_left ht a0]
  · have hh := pow_le_pow_left₀ (mul_nonneg (show 0≤3-m-n-m*n by
      linarith only [hm.2,hn.2,mul_le_one₀ hm.2 hn.1 hn.2]) hk.le) h2 2
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hh.trans (scale_middle hu),he]
  rw [one_mul]
  exact pow_le_pow_left₀ (by linarith only [hm.2,hn.2]) h3 2

lemma premium_cap (hm : m∈Set.Icc (0:ℝ) 1) (hn : n∈Set.Icc (0:ℝ) 1)
    (hu : u∈Set.Icc (0:ℝ) 1) (he : u^2=m*n) (hD : 0≤D) (hk : k∈Set.Icc (0:ℝ) 1)
    (h1 : D≤8*k) (h2 : D≤3*k+5*m*n) :
    D^2≤k*scale u^2 := by
  have h0 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤8) hu.1)
    (le_max_right (3+5*u^2) (8*u)) 2
  have hp := pow_le_pow_left₀ (show 0≤3+5*u^2 by positivity)
    (le_max_left (3+5*u^2) (8*u)) 2
  have hv : (8*(m*n))^2≤m*n*scale u^2 := by
    unfold scale
    rw [mul_pow,he] at h0
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h0 (mul_nonneg hm.1 hn.1)]
  rcases le_total k (m*n) with hh|hh
  · exact chord (r:=8) (s:=0) hk.1 hh (by simp) (by simpa using hv) hD (by simpa using h1)
  apply chord (r:=3) (s:=5*m*n) hh hk.2 _ _ hD h2
  · linarith only [hv]
  unfold scale
  rw [he] at hp ⊢
  linarith only [hp]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
