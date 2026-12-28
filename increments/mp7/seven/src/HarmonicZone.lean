import HarmonicGate
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ q j l m n c : ℝ}

lemma second (S : OneHigh.State r t p b x y s h k)
    (hz : τ*a r t p b b=averageT r t p b)
    (R : Rebalance.Restrictions x y s h k τ)
    (H : Zone x y s h k τ q)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) (hkh : k≤h) :
    1-x*y < weight x y τ*((h+k)/2-3*(1-k)/25)+J x y s := by
  obtain ⟨m,n,l,hm,hn,hl,h1,h2⟩ := tilted S H.high'
  have ha := weight_pos S.base.xpos S.base.ypos R.interior.1
  have hc : charge h k ∈ Set.Icc (1:ℝ) (107/100) := by
    unfold charge
    constructor <;> linarith only [H.high,H.high',S.extreme.2.2.1,S.extreme.2.2.2]
  have hc0 : 0<charge h k := zero_lt_one.trans_le hc.1
  have hD : (J x y s/weight x y τ)/charge h k ∈ Set.Icc (4/5:ℝ) (13/10) := by
    constructor
    · rw [le_div_iff₀ hc0]
      linarith only [H.dual.1,hc.2]
    rw [div_le_iff₀ hc0]
    linarith only [H.dual.2,hc.1]
  have hf := tilted_fee (e:=1-h) (f:=1-k) (u:=1-m) (v:=1-n)
    ⟨sub_nonneg.mpr S.extreme.2.2.1,sub_le_sub_left hkh _⟩
    (by linarith only [H.high']) ⟨sub_nonneg.mpr hm.2,sub_le_sub_left hm.1 _⟩
    ⟨sub_nonneg.mpr hn.2,sub_le_sub_left hn.1 _⟩ hD
  have hs : weight x y τ * posCost m n + J x y s*(negCost m n/charge h k) ≤
      weight x y τ*((h+k)/2-3*(1-k)/25)+J x y s := by
    have hu : posCost m n + (J x y s/weight x y τ)/charge h k*(negCost m n-charge h k)
        ≤ (h+k)/2-3*(1-k)/25 := by
      unfold posCost negCost charge
      unfold charge at hf
      linarith only [hf]
    have heq : weight x y τ * ((J x y s/weight x y τ)/charge h k*
        (negCost m n-charge h k))=J x y s*(negCost m n/charge h k)-J x y s := by
      field_simp
    linarith only [mul_le_mul_of_nonneg_left hu ha.le,heq]
  have hm' : 1-(1-m)/2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith only [hm.1,H.high,hm.2]
  have hn' : 1-89*(1-n)/100 ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith only [hn.1,H.high',hn.2]
  have hp : posCost m n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hm'.1 hn'.1,mul_le_one₀ hm'.2 hn'.1 hn'.2⟩
  have hp' : value 7 ≤ x*y*τ*posCost m n*l^2 := by
    rw [S.base.front,←hz]
    linarith only [mul_le_mul_of_nonneg_left h1
      (mul_pos (mul_pos S.base.xpos.1 S.base.ypos.1) R.interior.1).le]
  have hn'' : value 7 ≤ J x y s*(negCost m n/charge h k)*(1-l)^2 := by
    have hu : back t p b r.teamᶜ ≤ negCost m n/charge h k*(1-l)^2 := by
      apply le_of_mul_le_mul_left _ hc0
      rw [←mul_assoc,mul_div_cancel₀ _ hc0.ne']
      exact h2
    have hj0 : 0<J x y s :=
      pos_of_mul_pos_left ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq S.base.back)
        S.base.bpos.le
    rw [S.base.back,mul_assoc (J x y s)]
    exact mul_le_mul_of_nonneg_left hu hj0.le
  exact (line S.base.xpos.1 S.base.ypos.1 (product_unit S.base.xpos S.base.ypos R.interior hp)
    hl hp' hn'' hj he hv).trans_le hs

theorem exclude (S : OneHigh.State r t p b x y s h k)
    (hz : τ*a r t p b b=averageT r t p b)
    (R : Rebalance.Restrictions x y s h k τ)
    (hq : 0≤q) (hr : a r t p b (!b)=q^2*a r t p b b)
    (H : Zone x y s h k τ q)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hv
  obtain ⟨h0,h1⟩ := nested S hz R hq hr H hj he hv
  exact close S.base.xpos S.base.ypos R.interior S.order S.extreme.2.2.1 S.extreme.2.2.2 hq
    R.balance h0 H h1 (second S hz R H hj he hv)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
