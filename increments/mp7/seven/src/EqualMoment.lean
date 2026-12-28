import EqualNear
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

structure Moments (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (h q a d j m n : ℝ) : Prop where
  adm : Admissible t
  front : 0<Channel.a r t p b b
  back : 0<Solo.back t p b r.teamᶜ
  rate : Channel.a r t p b (!b)=q^2*Channel.a r t p b b
  qpos : 0≤q
  low : u r t p b (!b)+Channel.v r t p b (!b)=2*a*Solo.back t p b r.teamᶜ
  high : u r t p b b+Channel.v r t p b b=2*h*Solo.back t p b r.teamᶜ
  dl : jointPay r t p b (!b)=d*Solo.back t p b r.teamᶜ
  jh : jointPay r t p b b=j*Solo.back t p b r.teamᶜ
  mm : Channel.a r t p b b=m*rest t p b r.team^2
  nn : Solo.back t p b r.teamᶜ=n*(1-rest t p b r.team)^2

lemma Moments.fee (H : Moments r t p b h q a d j m n) {A B C : ℝ}
    (he : A*Channel.a r t p b b*(B*Solo.back t p b r.teamᶜ) ≤
      C*rest t p b r.team^2*(1-rest t p b r.team)^2) :
    A*B*(m*n)≤C := by
  have h1 := H.front.trans_eq H.mm
  have h2 := H.back.trans_eq H.nn
  have hu : 0<rest t p b r.team^2 := sq_pos_of_ne_zero (by
    intro hh;rw [hh] at h1;norm_num at h1)
  rw [H.mm,H.nn] at he
  have hv : 0<(1-rest t p b r.team)^2 := sq_pos_of_ne_zero (by
    intro hh;rw [hh] at h2;norm_num at h2)
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  linarith only [he]

lemma Moments.pay (H : Moments r t p b h q a d j m n)
    {A B C k : ℝ} (ha : Combined.Balances A A C) (hk : 0<k)
    (h1 : B=k*(1+C*q)) :
    B*(9-4*h-14*A*a)*(m*n) ≤ 5*k := by
  have h0 := Combined.simple r H.adm p b ha
  have he : (9-4*h-14*A*a)*Solo.back t p b r.teamᶜ ≤ 5*Combined.bill r t p b A A := by
    rw [H.high] at h0
    linarith only [h0,congrArg (fun z => A*z) H.low]
  have hu := Combined.combined r H.adm p b ha H.qpos H.rate
  have hb : 0<B := by
    rw [h1];exact mul_pos hk (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ha.2.2.1.1 H.qpos))
  apply H.fee
  rw [h1] at hb ⊢
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hb H.front).le,
    mul_le_mul_of_nonneg_left hu hk.le]

theorem Moments.budget (H : Moments r t p b h q a d j m n) :
    Budget h q a d j m n := by
  obtain ⟨h1,h2,h3⟩ := PricePair.offers r H.adm p b
  dsimp only [PricePair.neg,PricePair.due] at h1 h2 h3
  rw [H.rate,H.low,H.dl] at h1
  rw [H.high,H.jh] at h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply H.fee
    linarith only [h1]
  · rw [←one_mul (3-3*h+j)]
    apply H.fee
    linarith only [h2]
  · apply H.fee
    linarith only [h3]
  · have hh := H.pay (by norm_num [Combined.Balances,Combined.rebate] :
        Combined.Balances 1 1 1) (by norm_num : (0:ℝ)<1)
        (show 1+q=1*(1+1*q) by ring)
    linarith only [hh]
  · have hh := H.pay (by norm_num [Combined.Balances,Combined.rebate] :
        Combined.Balances (1/2) (1/2) (3/4)) (by norm_num : (0:ℝ)<4)
        (show 4+3*q=4*(1+(3/4)*q) by ring)
    linarith only [hh]
  intro ht
  obtain ⟨w,e,hw,he,ha,hb⟩ := Combined.near_prices r H.adm p b H.back H.high H.low
    (by linarith only [ht]) H.qpos H.rate
  rw [H.mm] at ha
  rw [H.nn] at hb
  refine ⟨w,e,hw,he,?_,?_⟩
  · rw [←mul_assoc] at ha
    change (50+7*q)*m*rest t p b r.team^2≤_ at ha
    exact le_of_mul_le_mul_right ha (sq_pos_of_ne_zero (by
      intro hh;have hv:=H.front.trans_eq H.mm;rw [hh] at hv;norm_num at hv))
  rw [←mul_assoc] at hb
  exact le_of_mul_le_mul_right hb (sq_pos_of_ne_zero (by
    intro hh;have hv:=H.back.trans_eq H.nn;rw [hh] at hv;norm_num at hv))


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
