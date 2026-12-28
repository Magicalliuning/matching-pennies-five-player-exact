import BandWings
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c d : ℝ}

lemma Shape.over (B : Shape x y z s h k τ) (S : OneHigh.State r t p b x y s h k)
    (ht : τ*a r t p b b=averageT r t p b)
    (hm : a r t p b b=m*l^2) (hn : back t p b r.teamᶜ=n*(1-l)^2)
    (hl : l∈Set.Icc (0:ℝ) 1) (hp : 0<m*n) (hj : 0<J x y s) :
    12380<gain z s τ*(m*n) := by
  have hh : 128*value 7^2=(8*x*y*τ*J x y s)*(m*n)*(16*l^2*(1-l)^2) := by
    rw [sq]
    conv_lhs => arg 2;arg 1;rw [S.base.front,←ht,hm]
    conv_lhs => arg 2;arg 2;rw [S.base.back,hn]
    unfold J;ring
  have hu : 0<8*x*y*τ*J x y s := by
    have hx := B.hx.open01.1
    have hy := B.hy.open01.1
    have hz := B.hu.1
    positivity
  have hk := lt_trans (by norm_num : (619/1000:ℝ)<6191442904430897288/(10:ℝ)^19)
    necessary_product
  rw [hh] at hk
  linarith only [hk,mul_le_of_le_one_right (mul_pos hu hp).le (Outer.quarter hl),
    mul_le_mul_of_nonneg_right (B.gain_le hj) hp.le]

lemma Shape.eliminate (B : Shape x y z s h k τ) (S : OneHigh.State r t p b x y s h k)
    (ht : τ*a r t p b b=averageT r t p b)
    (hr : a r t p b (!b)=q^2*a r t p b b) (hq : q∈Set.Ioc (1/20:ℝ) 1)
    (hstep : q*q<τ) : False := by
  obtain ⟨m,n,M,hm,hn⟩ := S.model
  let K := back t p b r.teamᶜ
  let A := (u r t p b (!b)+v r t p b (!b))/(2*K)
  let d := jointPay r t p b (!b)/K
  let j := jointPay r t p b b/K
  have hp : 0<K := S.base.bpos
  have hc : u r t p b (!b)+v r t p b (!b)=2*A*K := by unfold A;field_simp
  have hd : jointPay r t p b (!b)=d*K := (div_mul_cancel₀ _ hp.ne').symm
  have hj : jointPay r t p b b=j*K := (div_mul_cancel₀ _ hp.ne').symm
  have hj0 : 0≤j := by
    have H := mode r S.adm b b
    apply div_nonneg _ hp.le
    exact avg_nonneg (fun y => mul_nonneg (mul_nonneg (H.gx.range y).1 (H.gy.range y).1)
      (raw_nn _ _ _ y)) _
  have hH : u r t p b b+v r t p b b=2*((h+k)/2)*K := by rw [S.ha,S.hb];unfold K;ring
  have P : Equal.Moments r t p b ((h+k)/2) q A d j m n :=
    ⟨S.adm,S.base.apos.trans S.above,hp,hr,le_trans (by norm_num) hq.1.le,hc,hH,hd,hj,hm,hn⟩
  obtain ⟨hc0,hl⟩ := Harmonic.low_cost S hr hc
  have hN : 0<norm z τ := by
    unfold norm gap
    have h0 := sub_pos.mpr B.mid.open01.2
    have h1 := B.hu.1
    positivity
  have hmn := mul_pos M.hm.1 M.hn.1
  have R : Account z s τ q ((h+k)/2) A d j m n :=
    ⟨B.mid,B.hs,⟨B.hu.1,B.hu.2.le⟩,hq,hstep,B.height,hN,B.fpos,B.high,B.low hc0 hl,hc0,
      B.wing S ht hj hj0,div_nonneg (Equal.raw_low r S.adm p b).2 hp.le,
      overlap S B.hx B.hy hc hd,hmn,B.over S ht hm hn M.hl hmn M.jpos,P.budget⟩
  exact R.no

lemma large_mode (S : OneHigh.State r t p b x y s h k)
    (hx : Band x) (hy : Band y) (hs : s<1)
    (ht : τ*a r t p b b=averageT r t p b)
    (R : Rebalance.Restrictions x y s h k τ)
    (ha : a r t p b b <400*a r t p b (!b)) : False := by
  have hp := S.base.apos.trans S.above
  have h0 : 0<a r t p b (!b) := by linarith only [ha,hp]
  let q := Real.sqrt (a r t p b (!b)/a r t p b b)
  have hq0 : 0<q := Real.sqrt_pos.mpr (div_pos h0 hp)
  have hr : a r t p b (!b)=q^2*a r t p b b := by
    unfold q;rw [Real.sq_sqrt (div_pos h0 hp).le,div_mul_cancel₀ _ hp.ne']
  have hi : 1/20<q := by
    apply lt_of_pow_lt_pow_left₀ 2 hq0.le
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hr,ha]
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
  have he : q≤1 := le_of_sq_le_sq (by linarith only [hq,R.interior.2]) zero_le_one
  obtain ⟨_,e⟩ := S.entry
  have B : Shape x y ((x+y)/2) s h k τ :=
    ⟨hx,hy,S.order,by ring,⟨S.base.large e S.order,hs.le⟩,S.extreme.2.2.1,S.extreme.2.2.2,
      R.interior,R.balance⟩
  exact B.eliminate S ht hr ⟨hi,he⟩ hq

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
