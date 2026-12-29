import OddsNear
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c : ℝ}

lemma high_mass (S : OneHigh.State r t p b x y s h k) : 1/40000≤x*y := by
  obtain ⟨m,n,M,hm,_⟩ := S.model
  have hh := pow_le_one₀ M.hl.1 M.hl.2 (n:=2)
  have hu : averageT r t p b ≤ 1 := S.above.le.trans
    (hm.trans_le (mul_le_one₀ M.hm.2 (sq_nonneg _) hh))
  have hv : 1/40000≤value 7 := le_trans (by norm_num [Vlo]) lower_numeric.le
  rw [S.base.front] at hv
  exact hv.trans (mul_le_of_le_one_right (mul_pos S.base.xpos.1 S.base.ypos.1).le hu)

lemma low_pos (S : OneHigh.State r t p b x y s h k) (hs : s<1) :
    0<a r t p b (!b) := by
  obtain ⟨_,e⟩ := S.entry
  have H := S.base
  have hu : 0≤u r t p b (!b) := avg_nonneg (fun w =>
    mul_nonneg ((mode r S.adm b (!b)).gx.range w).1 (raw_nn _ _ _ w)) _
  have hv : 0≤v r t p b (!b) := avg_nonneg (fun w =>
    mul_nonneg ((mode r S.adm b (!b)).gy.range w).1 (raw_nn _ _ _ w)) _
  have h0 := mul_pos H.xpos.1 H.ypos.1
  have h1 := mul_pos H.xpos.1 (sub_pos.mpr H.ypos.2)
  have h2 := mul_pos H.ypos.1 (sub_pos.mpr H.xpos.2)
  have hh := H.axis_one e (!b)
  have hp := mul_pos (mul_pos h0 (sub_pos.mpr hs)) H.bpos
  have hr := mul_pos H.apos (add_pos_of_pos_of_nonneg hp
    (add_nonneg (mul_nonneg h1.le hu) (mul_nonneg h2.le hv)))
  apply pos_of_mul_pos_right _ (mul_pos (mul_pos H.dawn h0) H.bpos).le
  linarith only [hr,hh]

lemma direct (S : OneHigh.State r t p b x y s h k) (hs : s<1)
    (ho : 25*(y-x)≤x*(1-y))
    (ht : τ*a r t p b b=averageT r t p b)
    (R : Rebalance.Restrictions x y s h k τ)
    (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7≤headScore 2 j (pairBias j) := by
  have hp := S.base.apos.trans S.above
  have h0 := low_pos S hs
  let q := Real.sqrt (a r t p b (!b)/a r t p b b)
  have hq0 : 0<q := Real.sqrt_pos.mpr (div_pos h0 hp)
  have hr : a r t p b (!b)=q^2*a r t p b b := by
    unfold q;rw [Real.sq_sqrt (div_pos h0 hp).le,div_mul_cancel₀ _ hp.ne']
  have hu : a r t p b (!b) < averageT r t p b := by
    obtain ⟨_,e⟩ := S.entry
    have hz := prob_live e.zv b
    have hf := S.above
    unfold averageT Channel.gauge linear at hf ⊢
    have hl : a r t p b (!b) < a r t p b b := by
      apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz.2.le)
      linarith only [hf]
    linarith only [mul_lt_mul_of_pos_left hl hz.1]
  have hq : q*q<τ := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hu,hr,ht]
  have hl : q≤1 := le_of_sq_le_sq (by linarith only [hq,R.interior.2]) zero_le_one
  obtain ⟨_,e⟩ := S.entry
  have B : Shape x y ((x+y)/2) s h k τ :=
    ⟨S.base.xpos,S.base.ypos,ho,high_mass S,S.order,by ring,
      ⟨S.base.large e S.order,hs.le⟩,S.extreme.2.2.1,S.extreme.2.2.2,R.interior,R.balance⟩
  obtain ⟨hq',hc⟩ := B.reduce S ht hr ⟨hq0,hl⟩ hq
  have D : Info r t p b x y ((x+y)/2) s h k τ q :=
    ⟨S,B,ht,R,hr,hq0,hq'⟩
  exact Harmonic.exclude S ht R hq0.le hr (D.zone (hc.resolve_right D.unpriced)) hj he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
