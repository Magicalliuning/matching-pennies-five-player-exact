import JoinedPay
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {S : Team}
  {F G L R : Kernel} {d e m n D K A X Y B q h k l c a u v : ℝ}

lemma width_eq (r : Triangle) (ht : Admissible t) (p : Bias) (b j : Bool) :
    avg p (pair (Channel.L r t b j) (Channel.R r t b j))=width r t p b j^2 :=
  ((Channel.mode r ht b j).independent p).trans (width_sq r ht p b j).symm

lemma left_pay (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (hc : c∈Set.Icc (0:ℝ) 1) (hq : 0≤q)
    (hr : Channel.a r t p b (!b)=q^2*Channel.a r t p b b) :
    (1+c*q)*Channel.a r t p b b ≤
      (width r t p b b+c*width r t p b (!b))*rest t p b r.team^2 := by
  have hi := Channel.mode r ht b b
  have lo := Channel.mode r ht b (!b)
  have he (j : Bool) (z : Roll) :
      pair (Channel.L r t b j) (Channel.R r t b j) z∈Set.Icc (0:ℝ) 1 := by
    have hx := (Channel.mode r ht b j).gx.range z
    have hy := (Channel.mode r ht b j).gy.range z
    exact ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
  exact join_bound r t p b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (he b) (he (!b))
    (width_eq r ht p b b) (width_eq r ht p b (!b)) (weaken hi.private.1 hi.private.2)
    (weaken lo.private.1 lo.private.2) hq hc hr

theorem combined (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (ha : Balances a u c) (hq : 0≤q)
    (hr : Channel.a r t p b (!b)=q^2*Channel.a r t p b b) :
    (1+c*q)*Channel.a r t p b b*bill r t p b a u ≤
      rest t p b r.team^2*(1-rest t p b r.team)^2 := by
  have hm := left_pay r ht p b ha.2.2.1 hq hr
  have hn := right_pay r ht p b ha
  dsimp only at hn
  let A := width r t p b b+c*width r t p b (!b)
  have hp : 0≤A := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg ha.2.2.1.1 (Real.sqrt_nonneg _))
  have h0 := Channel.mode r ht b b
  have he : 0≤Channel.a r t p b b := avg_nonneg (fun z =>
    mul_nonneg (mul_nonneg (h0.gx.range z).1 (h0.gy.range z).1) (raw_nn _ _ _ z)) _
  rcases le_total (bill r t p b a u) 0 with hh|hh
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (add_nonneg zero_le_one (mul_nonneg ha.2.2.1.1 hq)) he) hh) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hv := mul_le_mul hm hn hh (mul_nonneg hp (sq_nonneg _))
  have hg := mul_nonneg (sq_nonneg (1-A))
    (mul_nonneg (sq_nonneg (rest t p b r.team)) (sq_nonneg (1-rest t p b r.team)))
  unfold A at hg
  linarith only [hv,hg]

lemma simple (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (ha : Balances a u c) :
    9/5*back t p b r.teamᶜ-2/5*(Channel.u r t p b b+Channel.v r t p b b)-
      7/5*(a*Channel.u r t p b (!b)+u*Channel.v r t p b (!b))≤bill r t p b a u := by
  have ho := Channel.mode r ht b b
  have hl := Channel.mode r ht b (!b)
  have h1 : 0≤Channel.jointPay r t p b (!b) := avg_nonneg
    (fun z => mul_nonneg (mul_nonneg (hl.gx.range z).1 (hl.gy.range z).1)
      (raw_nn _ _ _ z)) _
  have h2 : 0≤back t p b r.teamᶜ-Channel.u r t p b b-Channel.v r t p b b+Channel.jointPay r t p b b := by
    unfold back Channel.u Channel.v Channel.jointPay crossPay Soft.pay
    rw [←avg_sub,←avg_sub,←avg_add]
    apply avg_nonneg
    intro z
    have hf : Channel.L r t b b z≤1 := (ho.gx.range z).2
    have hg : Channel.R r t b b z≤1 := (ho.gy.range z).2
    unfold pair
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hg))
      (raw_nn t (!b) r.teamᶜ z)]
  unfold bill charge
  linarith only [h2,mul_nonneg (mul_nonneg ha.1.1 ha.2.1.1) h1,
    mul_nonneg (add_nonneg ha.1.1 ha.2.1.1) h1]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
