import HalfGrid

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
noncomputable section
variable {x y a b Y z D L r u v : ℝ}

lemma increasing (hx : 27/100≤x) (hv : v≤52/100)
    (hy : 1/2≤y) (hY : y≤Y) :
    y^2*(x+Y-v) ≤ Y^2*(x+y-v) := by
  have h1 : 0≤y*Y+(x-v)*(y+Y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0≤Y by linarith only [hy,hY]),
      mul_nonneg (sub_nonneg.mpr (hy.trans hY)) (show 0≤y by linarith only [hy]),
      mul_nonneg (show 0≤x-v+1/4 by linarith only [hx,hv]) (show 0≤y+Y by linarith only [hy,hY])]
  linarith only [mul_nonneg (sub_nonneg.mpr hY) h1]

lemma Sep.shift (h : Sep x y a b) (hl : x≤y) (hx : 27/100≤x)
    (hd : b*D=y^2) (hD : 0<D) (ha : a≤v) (hv : v≤52/100) (hY : y≤Y) :
    D*(x+Y-v) ≤ (1-v)*Y^2 := by
  have hy : 1/2≤y := by linarith only [cap_eighth,h.high hl]
  have he : x+y-v≤(1-v)*b := by
    linarith only [h.sep,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.hb)]
  have he' : D*(x+y-v) ≤ (1-v)*y^2 := by
    rw [←hd]
    linarith only [mul_le_mul_of_nonneg_left he hD.le]
  have h0 : 0<x+y-v := by linarith only [hx,hy,hv]
  apply le_of_mul_le_mul_right _ h0
  linarith only [mul_le_mul_of_nonneg_right he' (show 0≤x+Y-v by linarith only [hY,h0]),
    mul_le_mul_of_nonneg_left (increasing hx hv hy hY) (show 0≤1-v by linarith only [hv])]

lemma small_x (hx : x∈Set.Icc (0:ℝ) (1/2)) (hm : 1/3≤a)
    (hl : a*L=x^2) (hu : cap<L*D) (hd : D≤(1-x)^2) :
    27/100≤x := by
  have ha : 0<a := by linarith only [hm]
  have hh : a*(L*D)≤(x*(1-x))^2 := by
    rw [←mul_assoc,hl,mul_pow]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg x)
  by_contra! hr
  have he : x*(1-x)≤27/100*(1-27/100) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr.le) (show 0≤1-27/100-x by linarith only [hr])]
  linarith only [hh,pow_le_pow_left₀ (mul_nonneg hx.1 (by linarith only [hx.2])) he 2,
    mul_lt_mul_of_pos_left (cap_eighth.trans_lt hu) ha,hm]

lemma near (h : Sep x y a b) (hl : x≤y) (hm : 1/3≤a) (ha : a<1/2)
    (hL : a*L=x^2) (hd : b*D=y^2) (hD : 0<D) (hU : D≤(1-x)^2)
    (hu : cap<L*D) (hz : 0≤z) (hr : r∈Set.Icc (0:ℝ) (1/40))
    (hp : a=z^2*(1-r)) (hxy : x≤z^2*(1-y)+(1+z)/8) :
    8*(L*D)≤4-9/2*z+5*r ∧ 8*(L*D)≤9/8 := by
  have h1 : a≤z^2 := by linarith only [hp,mul_nonneg (sq_nonneg z) hr.1]
  have h2 : z^2≤(72/100:ℝ)^2 := by
    linarith only [hp,ha,mul_le_mul_of_nonneg_left hr.2 (sq_nonneg z)]
  have h3 : 57/100≤z :=
    le_of_sq_le_sq (by linarith only [h1,hm] : (57/100:ℝ)^2≤z^2) hz
  have h4 := le_of_sq_le_sq h2 (by norm_num)
  have hz0 := sq_pos_of_pos (by linarith only [h3] : 0<z)
  have hx := small_x ⟨h.hx.1,(h.small hl).le⟩ hm hL hu hU
  let Y := (z^2+(1+z)/8-x)/z^2
  have he : z^2*Y=z^2+(1+z)/8-x := mul_div_cancel₀ _ hz0.ne'
  have hy : y≤Y := by apply le_of_mul_le_mul_left _ hz0;linarith only [he,hxy]
  have hv : z^2≤52/100 := by linarith only [h2]
  have hb := h.shift hl hx hd hD h1 hv hy
  have hw := grid ⟨hx,(h.small hl).le⟩ ⟨h3,h4⟩ he
  have ht : 40*x^2*D≤(8-9/2*z)*z^2 := by
    apply le_of_mul_le_mul_right _
      (show 0<x+Y-z^2 by linarith only [hx,h.high hl,cap_eighth,hy,hv])
    linarith only [hw,mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
  have hs : 40*(1-r)*(L*D)≤8-9/2*z := by
    apply le_of_mul_le_mul_right _ hz0
    rw [hp] at hL
    linarith only [ht,congrArg (fun t => t*D) hL]
  constructor
  · linarith only [hs,mul_nonneg (show 0≤4-5*r by linarith only [hr.2])
      (sub_nonneg.mpr (cap_eighth.trans_lt hu).le)]
  linarith only [hs,h3,mul_le_mul_of_nonneg_right hr.2 (cap_pos.trans hu).le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
