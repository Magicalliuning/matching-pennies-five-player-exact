import ArmNetwork

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
open Wire Solo Channel
noncomputable section
variable {a x y s d B : ℝ}

def line (a : ℝ) := (1-2*a)*(19/40-89*a/100)-a*(1-a)

lemma line_le (ha : 27/100≤a) (hu : a≤31/100) :
    line a≤0 ∧ a^2*((1-a)+31/100*line a)≤39/625 := by
  rcases hu.eq_or_lt with h|h
  · rw [h]; norm_num [line]
  obtain ⟨u,hu',he⟩ := Wedge.rescale ha h
  constructor <;> rw [←sub_nonneg,he] <;> unfold line <;> field_simp <;> ring_nf <;> positivity

lemma small (ha : a∈Set.Icc (0:ℝ) (27/100)) (hs : s∈Set.Ioc (31/100:ℝ) 1)
    (d : ℝ) : a*d*((1-d)*(1-a*s))≤39/625 := by
  have h1 : 0≤1-a*s := sub_nonneg.mpr
    ((mul_le_of_le_one_right ha.1 hs.2).trans (by linarith only [ha.2]))
  have h2 := mul_nonneg (sub_nonneg.mpr ha.2)
    (show 0≤1-31/100*(a+27/100) by linarith only [ha.2])
  linarith only [h2,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hs.1.le),
    mul_nonneg (mul_nonneg ha.1 h1) (sq_nonneg (2*d-1))]

lemma cap (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hs : s∈Set.Ioc (31/100:ℝ) 1) (hu : x*y≤31/100)
    (hd : (1-d)*(1-x*y*s)=J x y s) :
    x*y*d*J x y s≤39/625 := by
  have hp := mul_pos hx.1 hy.1
  rcases le_or_gt (x*y) (27/100) with h|h
  · rw [←hd]; exact small ⟨hp.le,h⟩ hs d
  have ha : (1-x)*(1-y)≤19/40-89*(x*y)/100 := by
    have h0 : 21/40+189*(x*y)/100 ≤ x+y := by
      apply le_of_sq_le_sq _ (add_nonneg hx.1.le hy.1.le)
      have h1 : (21/40+189*(x*y)/100)^2 ≤ 4*(x*y) := by
        rcases hu.eq_or_lt with he|he
        · rw [he];norm_num
        obtain ⟨v,hv,hv'⟩ := Wedge.rescale h.le he
        rw [←sub_nonneg,hv'];field_simp;ring_nf;positivity
      linarith only [h1,sq_nonneg (x-y)]
    linarith only [h0]
  have h1 : (1-2*x*y)*((1-x)*(1-y))≤(1-2*(x*y))*(19/40-89*(x*y)/100) :=
    by rw [mul_assoc (2:ℝ) x y];exact mul_le_mul_of_nonneg_left ha (by linarith only [hu])
  have h2 : d*(1-x*y*s)=x*y*(1-x*y*s)+x*y*s*((1-x)*(1-y)) := by
    unfold J dark span off at hd
    linarith only [hd]
  have h3 : 0≤1-x*y*s := sub_nonneg.mpr
    ((mul_le_of_le_one_right hp.le hs.2).trans (by linarith only [hu]))
  have h4 : d*J x y s≤x*y*((1-x*y)+s*line (x*y)) := by
    rw [←hd]
    unfold line
    linarith only [mul_nonneg h3 (sq_nonneg (d-x*y)),
      congrArg (fun a => (1-2*x*y)*a) h2,
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le (by linarith only [hs.1] : (0:ℝ)≤s))]
  have h5 := line_le h.le hu
  linarith only [mul_le_mul_of_nonneg_left h4 hp.le,h5.2,
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg (x*y)) (sub_nonneg.mpr hs.1.le)) h5.1]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
