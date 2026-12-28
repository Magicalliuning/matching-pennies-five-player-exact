import Seven

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
noncomputable section
def L : ℝ := 64635024522468202118872498731268623 / 10^35
def U : ℝ := 64635024522468202118872498731268624 / 10^35
def Vlo : ℝ := 69549009835414900077725332562511 / 10^33
def Vhi : ℝ := 69549009835414900077725332562512 / 10^33

lemma bracket : ∃ r ∈ Set.Icc L U, rootEq r := by
  let F : ℝ → ℝ := fun r => 4 * r^7 - (1-r)^4 * (1+2*r)^3
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num [L,U] : L ≤ U)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (F L) (F U) by
      constructor <;> norm_num [F,L,U])
  exact ⟨r,hr,sub_eq_zero.mp he⟩

lemma qmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    pairBias x ≤ pairBias y := by
  have hy := hx.trans_le hxy
  unfold pairBias
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ x+y+x*y by positivity)]

lemma score_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    headScore 2 x (pairBias x) ≤ headScore 2 y (pairBias y) := by
  have hp : 0 < pairBias x := by unfold pairBias; positivity
  unfold headScore
  exact mul_le_mul (pow_le_pow_left₀ hx.le hxy _) (pow_le_pow_left₀ hp.le (qmono hx hxy) _)
    (sq_nonneg _) (pow_nonneg (hx.le.trans hxy) _)

theorem exact_max {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (he : rootEq r) :
    IsGreatest (groupPairsValues 2) (headScore 2 r (pairBias r)) := by
  have hb := (balance hr).mp he
  refine ⟨⟨1-r,⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩,
    pairBias r, Set.Ioo_subset_Icc_self (bias_range hr), ?_⟩,?_⟩
  · rw [show 1-(1-r)=r by ring,show 3*(1-r)^2-2*(1-r)^3 = (1-r)^2*(1+2*r) by ring]
    change headScore 2 r (pairBias r) =
      min (headScore 2 r (pairBias r)) (tailScore 2 r (pairBias r))
    rw [hb, min_self]
  · rintro _ ⟨a,ha,p,hp,rfl⟩
    have h := balanced_dominates (m:=2) (by decide) hr rfl hb
      (x:=1-a) ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hp
    unfold headScore tailScore at h
    rw [show (1-(1-a))^2*(1+2*(1-a))=3*a^2-2*a^3 by ring] at h
    exact h

theorem threshold_interval :
    ∃ w, IsGreatest (groupPairsValues 2) w ∧ Vlo < w ∧ w < Vhi := by
  obtain ⟨r,hr,he⟩ := bracket
  have hl : 0 < L := by norm_num [L]
  have hu : U < 1 := by norm_num [U]
  have h : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hl.trans_le hr.1,hr.2.trans_lt hu⟩
  refine ⟨_,exact_max h he,lt_of_lt_of_le ?_ (score_mono hl hr.1),
    lt_of_le_of_lt (score_mono h.1 hr.2) ?_⟩
  · norm_num [Vlo,headScore,pairBias,L]
  · norm_num [Vhi,headScore,pairBias,U]

theorem lower_numeric : Vlo < value 7 := by
  obtain ⟨w,hw,h,_⟩ := threshold_interval
  exact h.trans_le (seven_lower hw.1)

theorem necessary_product : 6191442904430897288 / (10:ℝ)^19 < 128 * value 7 ^ 2 := by
  have h : 0 < Vlo := by norm_num [Vlo]
  exact lt_trans (by norm_num [Vlo] : 6191442904430897288 / (10:ℝ)^19 < 128 * Vlo^2)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lower_numeric h.le (by decide)) (by norm_num))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
