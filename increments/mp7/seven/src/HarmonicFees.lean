import EqualCore
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
noncomputable section

variable {h k m n q c e f u v a H w d E W : ℝ}

/-- One column can be priced using both nested gates. -/
lemma nested_fee (hh : H ∈ Set.Icc (19/20:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) (1/20))
    (hc : c ∈ Set.Icc (4/5:ℝ) (13/10)) (ha : a ∈ Set.Icc (0:ℝ) (2*q^2))
    (hl : Equal.late H q a m n) :
    m+c*n ≤ H+c-9/100*q := by
  obtain ⟨w,d,hw,hd,h1,h2⟩ := hl (by linarith only [hh.1])
  let W := 12-7*H
  let E := Equal.eta q
  have he : E ∈ Set.Icc (50:ℝ) 51 := by
    unfold E Equal.eta
    constructor <;> linarith only [hq.1,hq.2]
  have hp : 0 < E := lt_of_lt_of_le (by norm_num) he.1
  have h0 : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  have h3 : a≤q/10 := by
    linarith only [ha.2,mul_le_mul_of_nonneg_left hq.2 hq.1]
  have hw' : 49/10≤W-a := by unfold W;linarith only [hh.2,h3,hq.2]
  have hw0 : 0<W-a := lt_of_lt_of_le (by norm_num) hw'
  have h4 : 50*1*W ≤ 7*c*E := by
    unfold W
    linarith only [mul_le_mul hc.1 he.1 (by norm_num) h0.le,hh.1]
  have h5 : (W-a)*n≤W-7*(w-H)-d := by unfold W;linarith only [h2]
  have ht := Equal.trade_line zero_lt_one h0 hp ha.1 hw0 hw hd h1 h5 h4
  have h6 : c*E*a ≤ (13/10)*51*(q/10) :=
    mul_le_mul (mul_le_mul hc.2 he.2 hp.le (by norm_num)) h3 ha.1 (by norm_num)
  have h7 : 2≤7*H-9/100*E := by linarith only [hh.1,he.2]
  have h8 := mul_le_mul_of_nonneg_left
    (mul_le_mul h7 hw' (by norm_num) (by linarith only [h7])) hq.1
  apply le_of_mul_le_mul_left _ (mul_pos hp hw0)
  unfold E Equal.eta at h6 h8 ht ⊢
  linarith only [h6,h8,ht,hq.1]

/-- For the tilted comparison, e,f are the failure probabilities given
exterior unanimity and u,v are their unconditional counterparts. -/
lemma tilted_fee (he : e ∈ Set.Icc (0:ℝ) f) (hf : f ≤ 1/20)
    (hu : u ∈ Set.Icc (0:ℝ) e) (hv : v ∈ Set.Icc (0:ℝ) f)
    (hc : c ∈ Set.Icc (4/5:ℝ) (13/10)) :
    (1-u/2)*(1-89*v/100) + c*((1+12*u/25)*(1+v)-(1+f+2*e/5)) ≤
      1-(e+f)/2-3*f/25 := by
  have hv' := hv.2.trans hf
  have h0 : (1-u/2)*(1-89*v/100)≤1-47*u/100-89*v/100 := by
    linarith only [hu.1,mul_le_mul_of_nonneg_left hv' hu.1]
  have h1 : (1+12*u/25)*(1+v)-(1+f+2*e/5)≤51*u/100-2*e/5+(v-f) := by
    linarith only [hu.1,mul_le_mul_of_nonneg_left hv' hu.1]
  have h2 : 51*u/100-2*e/5≤11*u/100 := by linarith only [hu.2]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤c by linarith only [hc.1])
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 (sub_nonpos.mpr hv.2))
    (sub_nonneg.mpr hc.1)
  linarith only [h0,h3,h4,mul_le_mul_of_nonneg_right hc.2 hu.1,he.2,hu.1,hv.1]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
