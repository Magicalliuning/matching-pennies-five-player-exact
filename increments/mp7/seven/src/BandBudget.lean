import BoxBand
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section

def gap (t : ℝ) := 2*(1-t)
def w (t s : ℝ) := 1-(2*t-1)*s
def lowR (t : ℝ) := 40000*(t*t)-1
def norm (t u : ℝ) := 44*gap t*u
def hiPay (t s u : ℝ) := 43*t*(w t s-u*(1-s))+gap t*u
def loPay (t s u q : ℝ) := 45*t*(w t s*q*q-u*(1-s))
def gain (t s u : ℝ) := 8*(t*t)*u*(20000*(1-t*t-t*t*gap t*s)+1)
def cut (t s u : ℝ) := lowR t*(u-1+gap t*s)
def factor (t u : ℝ) := u*(40000*u-lowR t)
def limit (t s u : ℝ) := lowR t*w t s-u*(40000*(2*t-t*t*(1+s))+3)

variable {t s u q H A d j m n : ℝ}
structure Account (t s u q H A d j m n : ℝ) : Prop where
  base : Band t
  hs : s∈Set.Ioc (31/100:ℝ) 1
  hu : u∈Set.Ioc (0:ℝ) 1
  hq : q∈Set.Ioc (1/20:ℝ) 1
  step : q*q<u
  big : limit t s u<0
  normPos : 0<norm t u
  factorPos : 0<factor t u
  hi : norm t u*H≤hiPay t s u
  lo : norm t u*A≤loPay t s u q
  loPos : 0≤A
  overlap : cut t s u≤factor t u*j
  bottom : 0≤d
  small : 2*A-79/100*s≤d
  pos : 0<m*n
  over : 12380<gain t s u*(m*n)
  fee : Equal.Budget H q A d j m n

lemma conflict {N X P C G M : ℝ} (hn : 0<N) (hm : 0<M) (hc : 0<C)
    (h1 : 12380<G*M) (h2 : X≤N*P) (h3 : P*M≤C) (h4 : C*G*N≤12380*X) : False := by
  have hh : X*M≤N*C := (mul_le_mul_of_nonneg_right h2 hm.le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h3 hn.le)
  linarith only [hh,mul_le_mul_of_nonneg_right h4 hm.le,mul_lt_mul_of_pos_right h1 (mul_pos hc hn)]

lemma Account.no (B : Account t s u q H A d j m n) : False := by
  obtain ⟨i,hi⟩ := options B.base B.hs B.hu B.hq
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
  have hp : 0<q := lt_trans (by norm_num) B.hq.1
  have h1 : 0<100+231*q*q := by positivity
  cases i
  · exact B.big.not_ge hi
  · change 0≤0-1000000*Y-1 at hi
    linarith only [hi,hA,mul_nonneg hn.le B.loPos]
  · exact B.step.not_ge (sub_nonneg.mp hi)
  · change 0≤12380*((3*N-3*X)*F+N*Z)-G*N*F at hi
    apply conflict (N:=N*F) (X:=(3*N-3*X)*F+N*Z) (mul_pos hn hf) B.pos zero_lt_one hm _
      B.fee.high1 _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_right hH hf.le,mul_le_mul_of_nonneg_left hj hn.le]
  · change 0≤50*12380*((7*N-8*X)*F+3*N*Z)-101*G*N*F at hi
    apply conflict (N:=N*F) (X:=50*((7*N-8*X)*F+3*N*Z)) (mul_pos hn hf) B.pos
      (by norm_num : (0:ℝ)<101) hm _ B.fee.high2 _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_right hH hf.le,mul_le_mul_of_nonneg_left hj hn.le]
  · change 0≤12380*(100+231*q*q)*(4*N-4*Y)-400*G*N at hi
    apply conflict (X:=(100+231*q*q)*(4*N-4*Y)) hn B.pos
      (by norm_num : (0:ℝ)<400) hm _ B.fee.cheap _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hA h1.le,mul_nonneg (mul_pos h1 hn).le B.bottom]
  · change 0≤12380*(100+231*q*q)*(400*N-200*Y-79*s*N)-40000*G*N at hi
    apply conflict (X:=(100+231*q*q)*(400*N-200*Y-79*s*N)) (N:=100*N)
      (mul_pos (by norm_num) hn) B.pos (by norm_num : (0:ℝ)<400) hm _ B.fee.cheap _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hA h1.le,
      mul_le_mul_of_nonneg_left B.small (mul_pos h1 hn).le]
  · change 0≤12380*(1+q)*(9*N-4*X-14*Y)-5*G*N at hi
    apply conflict (X:=(1+q)*(9*N-4*X-14*Y)) hn B.pos (by norm_num : (0:ℝ)<5)
      hm _ B.fee.sqr _
    swap
    · linarith only [hi]
    linarith only [mul_le_mul_of_nonneg_left hH (add_pos zero_lt_one hp).le,
      mul_le_mul_of_nonneg_left hA (add_pos zero_lt_one hp).le]
  change 0≤12380*(4+3*q)*(9*N-4*X-7*Y)-20*G*N at hi
  apply conflict (X:=(4+3*q)*(9*N-4*X-7*Y)) hn B.pos (by norm_num : (0:ℝ)<20)
    hm _ B.fee.half _
  swap
  · linarith only [hi]
  have hu : 0≤4+3*q := by positivity
  linarith only [mul_le_mul_of_nonneg_left hH hu,mul_le_mul_of_nonneg_left hA hu]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
