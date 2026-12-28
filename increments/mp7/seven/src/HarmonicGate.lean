import HarmonicTilt
import TipTest
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ q j l m n c : ℝ}

lemma product_unit (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : τ ∈ Set.Ioo (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    x*y*τ*m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (mul_pos (mul_pos hx.1 hy.1) hz.1).le hm.1,
    mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hx.2.le hy.1.le hy.2.le) hz.1.le hz.2.le) hm.1 hm.2⟩

lemma low_cost (S : OneHigh.State r t p b x y s h k)
    (hr : a r t p b (!b)=q^2*a r t p b b)
    (hc : u r t p b (!b)+v r t p b (!b)=2*c*back t p b r.teamᶜ) :
    0≤c ∧ x*y*(1-s)+2*x*(1-y)*c ≤ OneHigh.massD x y s h k*q^2 := by
  have hp := S.base.bpos
  have hc' : 0≤c := by
    apply nonneg_of_mul_nonneg_left _ hp
    linarith only [hc,(Equal.raw_low r S.adm p b).1]
  have hv : 0≤v r t p b (!b) := avg_nonneg (fun z =>
    mul_nonneg ((mode r S.adm b (!b)).gy.range z).1 (raw_nn _ _ _ z)) _
  obtain ⟨_,e⟩ := S.entry
  have hh := S.base.axis_one e (!b)
  rw [hr] at hh
  have hl : OneHigh.massD x y s h k * averageT r t p b =
      x*y*theta x y s*a r t p b b := S.link
  have hd : (OneHigh.massD x y s h k*q^2)*back t p b r.teamᶜ =
      x*y*(1-s)*back t p b r.teamᶜ+x*(1-y)*u r t p b (!b)+y*(1-x)*v r t p b (!b) := by
    apply mul_left_cancel₀ S.base.apos.ne'
    linarith only [hh,congrArg (fun a => a*q^2*back t p b r.teamᶜ) hl]
  refine ⟨hc',?_⟩
  apply le_of_mul_le_mul_right _ hp
  linarith only [hd,congrArg (fun a => x*(1-y)*a) hc,mul_le_mul_of_nonneg_right S.order hv]

lemma nested (S : OneHigh.State r t p b x y s h k)
    (hz : τ*a r t p b b=averageT r t p b)
    (R : Rebalance.Restrictions x y s h k τ)
    (hq : 0≤q) (hr : a r t p b (!b)=q^2*a r t p b b)
    (H : Zone x y s h k τ q)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) :
    x*y*(1-s) ≤ OneHigh.massD x y s h k*q^2 ∧
      1-x*y < weight x y τ*((h+k)/2-9/100*q)+J x y s := by
  obtain ⟨m,n,M,hm,hn⟩ := S.model
  let B := back t p b r.teamᶜ
  let c := (u r t p b (!b)+v r t p b (!b))/(2*B)
  have hp : 0<B := S.base.bpos
  have hc : u r t p b (!b)+v r t p b (!b)=2*c*B := by unfold c; field_simp
  obtain ⟨hc0,hcost⟩ := low_cost S hr hc
  have hu := mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) S.base.xpos.1)
    (sub_pos.mpr S.base.ypos.2)
  have h0 := mul_nonneg (mul_pos S.base.xpos.1 S.base.ypos.1).le (sub_nonneg.mpr S.base.range.2)
  have hc1 : c≤2*q^2 := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hcost,h0,mul_le_mul_of_nonneg_right H.small (sq_nonneg q)]
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hu.le hc0)) hcost,?_⟩
  have hhigh : u r t p b b+v r t p b b=2*((h+k)/2)*B := by rw [S.ha,S.hb]; unfold B;ring
  have P : Equal.Moments r t p b ((h+k)/2) q c (jointPay r t p b (!b)/B)
      (jointPay r t p b b/B) m n :=
    ⟨S.adm,S.base.apos.trans S.above,hp,hr,hq,hc,hhigh,(div_mul_cancel₀ _ hp.ne').symm,
      (div_mul_cancel₀ _ hp.ne').symm,hm,hn⟩
  have hH : (h+k)/2 ∈ Set.Icc (19/20:ℝ) 1 := by
    constructor <;> linarith only [H.high,H.high',M.hi,M.hi']
  have ha := weight_pos S.base.xpos S.base.ypos R.interior.1
  have hf := nested_fee hH ⟨hq,H.low⟩
    (show J x y s/weight x y τ ∈ Set.Icc (4/5:ℝ) (13/10) from
      ⟨le_trans (by norm_num) H.dual.1,H.dual.2⟩) ⟨hc0,hc1⟩ P.budget.exact
  have hl := mul_le_mul_of_nonneg_left hf ha.le
  rw [mul_add,←mul_assoc _ (J x y s/_),mul_div_cancel₀ _ ha.ne'] at hl
  have hf' := mul_div_cancel₀ (J x y s) ha.ne'
  have hd : value 7≤x*y*τ*m*rest t p b r.team^2 := by
    rw [S.base.front,←hz,hm];exact le_of_eq (by ring)
  have hh := line S.base.xpos.1 S.base.ypos.1
    (product_unit S.base.xpos S.base.ypos R.interior ⟨M.hm.1.le,M.hm.2⟩)
    M.hl hd M.hw.le hj he hv
  linarith only [hl,hh,hf']

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
