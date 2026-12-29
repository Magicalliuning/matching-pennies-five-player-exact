import OddsShape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel BandProof
noncomputable section


def Central (t s u : ℝ) := 610/1000≤t ∧ t≤670/1000 ∧ u≤t+16/1000 ∧
    50*20000*(1-t*t-t*t*gap t*s)≥43*(40000*t-lowR t)*u ∧ 60/100≤u ∧ 99/100≤s

def Price (t s u : ℝ) := 0<Outer.scale u ∧ Outer.upper t u∈Set.Icc (87/100:ℝ) 1 ∧
    gain t s u*(1+(1-Outer.upper t u)^2) ≤ 12380*Harmonic.charge (Outer.upper t u) (Outer.upper t u)

def Final (t s u q : ℝ) := q≤1/20 ∧ (Central t s u ∨ Price t s u)
variable {t s u q H A d j m n : ℝ}
structure Account (t s u q H A d j m n : ℝ) : Prop where
  base : t∈Set.Ioo (0:ℝ) 1
  hs : s∈Set.Ioc (31/100:ℝ) 1
  hu : u∈Set.Ioc (0:ℝ) 1
  hq : q∈Set.Ioc (0:ℝ) 1
  step : q*q<u
  big : limit t s u<0
  normPos : 0<norm t u
  factorPos : 0<factor t u
  hi : norm t u*H≤hiPay t s u
  lo : norm t u*A≤loPay t s u q
  loPos : 0≤A
  overlap : cut t s u≤factor t u*j
  bottom : 0≤d
  small : (2*A-d)*(40000-lowR t)≤(80000*t-2*lowR t)*s
  lowR_lt : lowR t<40000
  mn : m*n≤1
  pos : 0<m*n
  over : 12380<gain t s u*(m*n)
  fee : Equal.Budget H q A d j m n

lemma Account.final (B : Account t s u q H A d j m n) : Final t s u q := by
  obtain ⟨i,hi,hb⟩ := options B.base B.hs B.hu B.hq
  let N := norm t u
  let F := factor t u
  let X := hiPay t s u
  let Y := loPay t s u q
  let Z := cut t s u
  let G := gain t s u
  have hn : 0<N := B.normPos
  have hf : 0<F := B.factorPos
  have hH : N*H≤X := B.hi
  have hA : N*A≤Y := B.lo
  have hj : Z≤F*j := B.overlap
  have hm : 12380<G*(m*n) := B.over
  have hp : 0<q := B.hq.1
  have h1 : 0<100+231*q*q := by positivity
  have hG : 12380<G := by
    have hg : 0<G := pos_of_mul_pos_left (lt_trans (by norm_num) hm) B.pos.le
    exact hm.trans_le (mul_le_of_le_one_right hg.le B.mn)
  cases i
  · exact (B.big.not_ge hi).elim
  · change 0≤0-1000000*Y-1 at hi
    linarith only [hi,hA,mul_nonneg hn.le B.loPos]
  · exact (B.step.not_ge (sub_nonneg.mp hi)).elim
  · change 0≤12380*((3*N-3*X)*F+N*Z)-G*N*F at hi
    exfalso
    apply conflict (N:=N*F) (X:=(3*N-3*X)*F+N*Z) (mul_pos hn hf) B.pos zero_lt_one hm _
      B.fee.high1 _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_right hH hf.le,mul_le_mul_of_nonneg_left hj hn.le]
  · change 0≤50*12380*((7*N-8*X)*F+3*N*Z)-101*G*N*F at hi
    exfalso
    apply conflict (N:=N*F) (X:=50*((7*N-8*X)*F+3*N*Z)) (mul_pos hn hf) B.pos
      (by norm_num : (0:ℝ)<101) hm _ B.fee.high2 _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_right hH hf.le,mul_le_mul_of_nonneg_left hj hn.le]
  · change 0≤12380*(100+231*q*q)*(4*N-4*Y)-400*G*N at hi
    exfalso
    apply conflict (X:=(100+231*q*q)*(4*N-4*Y)) hn B.pos
      (by norm_num : (0:ℝ)<400) hm _ B.fee.cheap _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hA h1.le,mul_nonneg (mul_pos h1 hn).le B.bottom]
  · let R := lowR t
    have hr : 0<40000-R := sub_pos.mpr B.lowR_lt
    change 0≤12380*(100+231*q*q)*((4*N-2*Y)*(40000-R)-(80000*t-2*R)*s*N)-400*G*N*(40000-R) at hi
    have hd : (2*A-d)*(40000-R)≤(80000*t-2*R)*s := B.small
    exfalso
    apply conflict (X:=(100+231*q*q)*((4*N-2*Y)*(40000-R)-(80000*t-2*R)*s*N)) (N:=N*(40000-R))
      (mul_pos hn hr) B.pos (by norm_num : (0:ℝ)<400) hm _ B.fee.cheap _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hA (mul_pos h1 hr).le,
      mul_le_mul_of_nonneg_left hd (mul_pos h1 hn).le]
  · change 0≤12380*(1+q)*(9*N-4*X-14*Y)-5*G*N at hi
    exfalso
    apply conflict (X:=(1+q)*(9*N-4*X-14*Y)) hn B.pos (by norm_num : (0:ℝ)<5)
      hm _ B.fee.sqr _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hH (add_pos zero_lt_one hp).le,
      mul_le_mul_of_nonneg_left hA (add_pos zero_lt_one hp).le]
  · exfalso
    change 0≤12380*(4+3*q)*(9*N-4*X-7*Y)-20*G*N at hi
    apply conflict (X:=(4+3*q)*(9*N-4*X-7*Y)) hn B.pos (by norm_num : (0:ℝ)<20)
      hm _ B.fee.half _
    swap
    · linarith only [hi]
    have hu : 0≤4+3*q := by positivity
    linarith only [mul_le_mul_of_nonneg_left hH hu,mul_le_mul_of_nonneg_left hA hu]
  · change 0≤12380-G at hi
    linarith only [hG,hi]
  · change 0≤10000*(400*u*(1-s)-w t s)-1 at hi
    change 0≤1-20*q at hb
    have hw : 0<w t s := by
      unfold w
      linarith only [B.hs.2,mul_pos (sub_pos.mpr B.base.2) (show 0<s by linarith only [B.hs.1])]
    have hy : 0≤loPay t s u q := (mul_nonneg hn.le B.loPos).trans hA
    unfold loPay at hy
    have hz := nonneg_of_mul_nonneg_right hy (mul_pos (by norm_num : (0:ℝ)<45) B.base.1)
    linarith only [hi,hz,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (show q≤1/20 by linarith only [hb]) 2) hw.le]
  · obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := hb
    change 0≤1-20*q at a
    change 0≤1000*t-610 at hi
    change 0≤670-1000*t at b
    change 0≤1000*(t-u)+16 at c
    change 0≤50*20000*(1-t*t-t*t*gap t*s)-43*(40000*t-lowR t)*u at d
    change 0≤100*u-60 at e
    change 0≤100*s-99 at f
    refine ⟨?_,Or.inl ⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith only [hi,a,b,c,d,e,f]
  · obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hb
    change 0≤1-20*q at a
    change 0≤Outer.scale u-1 at b
    change 0≤100*(399*t)-87*Outer.scale u at c
    change 0≤Outer.scale u-399*t at d
    have hL : 0<Outer.scale u := by linarith only [b]
    refine ⟨by linarith only [a],Or.inr ⟨hL,?_,?_⟩⟩
    · rw [Outer.upper,Set.mem_Icc,le_div_iff₀ hL,div_le_iff₀ hL]
      constructor <;> linarith only [c,d]
    change 0≤12380*Outer.scale u*(12*Outer.scale u-7*(399*t))-
      5*G*(Outer.scale u*Outer.scale u+(Outer.scale u-399*t)^2) at hi
    have he : Outer.scale u * Outer.upper t u=399*t := mul_div_cancel₀ _ hL.ne'
    change G*(1+(1-Outer.upper t u)^2) ≤ _
    unfold Harmonic.charge
    rw [←he] at hi
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
    linarith only [hi]
  all_goals exact hb.elim

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
