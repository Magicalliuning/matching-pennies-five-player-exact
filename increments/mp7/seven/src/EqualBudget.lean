import EqualOptions
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

def late (h q a m n : ℝ) :=
  6≤7*h → ∃ w d, h≤w ∧ 0≤d ∧ eta q*m≤50*w+7*d ∧
    (12-7*h-a)*n≤12-7*w-d

structure Budget (h q a d j m n : ℝ) : Prop where
  cheap : (100+231*q*q)*(4-4*a+d)*(m*n) ≤ 400
  high1 : (3-3*h+j)*(m*n) ≤ 1
  high2 : 50*(7-8*h+3*j)*(m*n) ≤ 101
  sqr : (1+q)*(9-4*h-14*a)*(m*n) ≤ 5
  half : (4+3*q)*(9-4*h-7*a)*(m*n) ≤ 20
  exact : late h q a m n

structure Test (x s h q a d j m n l : ℝ) : Prop where
  base : Hull x s h q
  a0 : 0≤a
  al : need x s h q=a*norm x
  low : 0≤d
  small : 2*a*(1+x)-2*x*s≤(1+x)*d
  large : share x s h≤divide x s h*j
  hl : l∈Set.Icc (0:ℝ) 1
  hm : m∈Set.Ioc (0:ℝ) 1
  hn : n∈Set.Ioc (0:ℝ) 1
  hv : den x s h*value 7=num x s*m*l^2
  hw : value 7=cash x s*n*(1-l)^2
  ini : 619*den x s h<1000*gain x s*(m*n)
  fees : Budget h q a d j m n

variable {P R G M D C L : ℝ}

lemma cost_out (hD : 0<D) (hM : 0<M) (hC : 0<C)
    (h1 : 619*D<1000*G*M) (h2 : L≤R*P) (h3 : P*M≤C)
    (h4 : C*1000*G*R≤619*D*L) (hR : 0<R) : False := by
  have hh : L*M≤R*C :=
    (mul_le_mul_of_nonneg_right h2 hM.le).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h3 hR.le)
  linarith only [mul_le_mul_of_nonneg_left hh hD.le,mul_le_mul_of_nonneg_right h4 hM.le,
    mul_lt_mul_of_pos_right h1 (mul_pos hR hC)]

lemma Test.cpos (H : Test x s h q a d j m n l) : 0<cash x s :=
  pos_of_mul_pos_left (pos_of_mul_pos_left
    ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq H.hw) (sq_nonneg _)) H.hn.1.le

lemma Test.short (H : Test x s h q a d j m n l) :
    619<8000*x*x*cash x s := by
  have h1 : x*pre x s<den x s h := by
    unfold pre den
    linarith only [mul_pos (sub_pos.mpr H.base.hx.2) (sub_pos.mpr H.base.hh.1)]
  have h2 : num x s<x*x*den x s h := by
    unfold num
    linarith only [mul_lt_mul_of_pos_left h1 (mul_pos H.base.hx.1 H.base.hx.1)]
  have hp := H.ini
  unfold gain at hp
  apply lt_of_mul_lt_mul_right _ H.base.dpos.le
  linarith only [hp,mul_lt_mul_of_pos_right h2 H.cpos,
    mul_le_of_le_one_right (mul_pos H.base.ppos H.cpos).le (mul_le_one₀ H.hm.2 H.hn.1.le H.hn.2)]

lemma Test.narrow (H : Test x s h q a d j m n l) : Near x s h q := by
  have hx := H.base.hx.1
  have hq := H.base.hq.1
  have hb := H.base.dpos
  have hm := mul_pos H.hm.1 H.hn.1
  cases options H.base with
  | short hh => exact (H.short.not_ge hh).elim
  | j hh =>
    exfalso
    apply cost_out (L:=(3-3*h)*divide x s h+share x s h) hb hm zero_lt_one H.ini _ H.fees.high1 _ H.base.rpos
    · linarith only [H.large]
    linarith only [hh]
  | k hh =>
    exfalso
    apply cost_out (R:=divide x s h) (L:=50*((7-8*h)*divide x s h+3*share x s h))
      hb hm (by norm_num : (0:ℝ)<101) H.ini _ H.fees.high2 _ H.base.rpos
    · linarith only [H.large]
    linarith only [hh]
  | low hh =>
    exfalso
    apply cost_out (L:=(100+231*q*q)*(4*norm x-4*need x s h q))
      hb hm (by norm_num : (0:ℝ)<400) H.ini _ H.fees.cheap _ H.base.npos
    · rw [H.al]
      linarith only [mul_nonneg (mul_nonneg H.base.npos.le (by positivity : 0≤100+231*q*q)) H.low]
    linarith only [hh]
  | lowc hh =>
    exfalso
    apply cost_out (L:=(100+231*q*q)*((4*norm x-2*need x s h q)*(1+x)-2*x*s*norm x))
      hb hm (by norm_num : (0:ℝ)<400) H.ini _ H.fees.cheap _
      (mul_pos H.base.npos (add_pos zero_lt_one hx))
    · rw [H.al]
      linarith only [mul_le_mul_of_nonneg_left H.small
        (mul_nonneg H.base.npos.le (by positivity : 0≤100+231*q*q))]
    linarith only [hh]
  | sqr hh =>
    exfalso
    apply cost_out (L:=(1+q)*((9-4*h)*norm x-14*need x s h q))
      hb hm (by norm_num : (0:ℝ)<5) H.ini _ H.fees.sqr _ H.base.npos
    · rw [H.al];exact le_of_eq (by ring)
    linarith only [hh]
  | half hh =>
    exfalso
    apply cost_out (L:=(4+3*q)*((9-4*h)*norm x-7*need x s h q))
      hb hm (by norm_num : (0:ℝ)<20) H.ini _ H.fees.half _ H.base.npos
    · rw [H.al];exact le_of_eq (by ring)
    linarith only [hh]
  | near hh => exact hh


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
