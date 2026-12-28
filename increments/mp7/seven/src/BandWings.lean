import BandShape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c d : ℝ}

lemma Shape.sep (B : Shape x y z s h k τ) : x*y<τ := by
  have hw : OneHigh.massD x y s h k < theta x y s := by
    have h1 := mul_le_of_le_one_right (mul_pos B.hx.open01.1 (sub_pos.mpr B.hy.open01.2)).le B.hh
    have h2 := mul_le_of_le_one_right (mul_pos B.hy.open01.1 (sub_pos.mpr B.hx.open01.2)).le B.hk
    have h3 := mul_pos (mul_pos (sub_pos.mpr B.hx.open01.2) (sub_pos.mpr B.hy.open01.2))
      (show 0<1+s by linarith only [B.hs.1])
    unfold OneHigh.massD theta
    linarith only [h1,h2,h3]
  have he := B.link
  unfold TwoHigh.meanNum at he
  have hp : 0<theta x y s := by
    unfold theta
    linarith only [mul_le_of_le_one_right (show 0≤x+y-1 by linarith only [B.hx.1,B.hy.1])
      B.hs.2,B.hx.open01.2,B.hy.open01.2]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [he,mul_lt_mul_of_pos_right hw B.hu.1]

lemma Shape.fpos (B : Shape x y z s h k τ) : 0<factor z τ := by
  apply mul_pos B.hu.1
  unfold lowR
  linarith only [B.dist.2,B.sep]

lemma Shape.wing (B : Shape x y z s h k τ) (S : OneHigh.State r t p b x y s h k)
    (ht : τ*a r t p b b=averageT r t p b)
    (he : jointPay r t p b b=j*back t p b r.teamᶜ)
    (hj : 0≤j) : cut z s τ≤factor z τ*j := by
  have hx : x*y/τ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg B.xy.le B.hu.1.le,(div_lt_one B.hu.1).mpr B.sep⟩
  have hr := mode r S.adm b b
  have hk (w : Roll) : pair (Channel.L r t b b) (Channel.R r t b b) w∈Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hr.gx.range w).1 (hr.gy.range w).1,
      mul_le_one₀ (hr.gx.range w).2 (hr.gy.range w).1 (hr.gy.range w).2⟩
  have hv : τ^2*(x*y/τ)*a r t p b b=value 7 := by
    rw [show τ^2*(x*y/τ)=x*y*τ by have hh := B.hu.1;field_simp,mul_assoc,ht,S.base.front]
  have hu : Pool.shade (back t p b r.teamᶜ) (jointPay r t p b b) τ (x*y/τ) ≤ value 7 :=
    Pool.wing_tight r t b p hk (Combined.weaken hr.private.1 hr.private.2)
      ⟨B.hu.1.le,B.hu.2.le⟩ hx hv
  rw [he,S.base.back] at hu
  have hh : ∀ K : ℝ, Pool.shade K (j*K) τ (x*y/τ) =
      (1-x*y*(2-τ))*K-τ*(τ-x*y)*(j*K) := by
    intro K;have hz := B.hu.1;unfold Pool.shade;field_simp
  rw [hh] at hu
  unfold dark span off at hu
  have h0 : x*y*(τ-1+gap z*s) ≤ τ*(τ-x*y)*j := by
    apply le_of_mul_le_mul_right _ S.base.bpos
    rw [show gap z=2-x-y by unfold gap;linarith only [B.sum]]
    linarith only [hu]
  have hl : lowR z ≤ 40000*(x*y) := by unfold lowR;linarith only [B.dist.2]
  have hl0 : 0≤lowR z := by
    unfold lowR
    linarith only [mul_le_mul B.mid.1 B.mid.1 (by norm_num) B.mid.open01.1.le]
  unfold cut factor
  apply le_of_mul_le_mul_left _ B.xy
  linarith only [mul_le_mul_of_nonneg_left h0 hl0,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg τ) hj)]

lemma overlap (S : OneHigh.State r t p b x y s h k)
    (hx : Band x) (hy : Band y)
    (hl : u r t p b (!b)+v r t p b (!b)=2*c*back t p b r.teamᶜ)
    (hd : jointPay r t p b (!b)=d*back t p b r.teamᶜ) :
    2*c-79/100*s≤d := by
  have hv := (gauge_cap p r b (either_mono r S.adm p b)).1
  have h1 : Channel.gauge p r b (Channel.either r t p b) = Channel.gauge p r b (u r t p b)+
      Channel.gauge p r b (Channel.v r t p b)-Channel.gauge p r b (jointPay r t p b) := by
    unfold Channel.gauge linear Channel.either;ring
  rw [h1,S.base.bright,S.base.dull,Channel.either,hl,hd] at hv
  have he : x+y-79/100≤cost x y*(x*y) := by
    rw [cost,div_mul_eq_mul_div,le_div_iff₀ (span_pos hx.open01 hy.open01)]
    unfold span off
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),hx.2,hy.2]
  have hb := S.base.bpos
  apply le_of_mul_le_mul_right _ hb
  linarith only [hv,S.base.joint,mul_le_mul_of_nonneg_right he (mul_pos S.base.range.1 hb).le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
