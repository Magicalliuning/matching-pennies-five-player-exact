import EqualHigh
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

variable {g k : ℝ}

lemma raw_low (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    0≤u r t p b (!b)+Channel.v r t p b (!b) ∧ 0≤jointPay r t p b (!b) := by
  have hc := mode r ht b (!b)
  refine ⟨add_nonneg (avg_nonneg (fun z => mul_nonneg (hc.gx.range z).1 (raw_nn _ _ _ z)) _)
    (avg_nonneg (fun z => mul_nonneg (hc.gy.range z).1 (raw_nn _ _ _ z)) _),?_⟩
  exact avg_nonneg (fun z => mul_nonneg (mul_nonneg (hc.gx.range z).1 (hc.gy.range z).1)
    (raw_nn _ _ _ z)) _

lemma lower_sum (H : OneHigh.State r t p b x x s g k)
    (hm : u r t p b (!b)+Channel.v r t p b (!b)=2*a*back t p b r.teamᶜ) :
    0≤a ∧ a<x*s := by
  obtain ⟨_,_,_,hd⟩ := H.optimal
  have hi := H.base.bright
  have hj := H.base.dull
  have hu : u r t p b (!b)<Channel.gauge p r b (u r t p b) := by
    unfold Channel.gauge linear
    linarith only [mul_lt_mul_of_pos_left hd.both.1 (prob_live hd.axis b).1]
  have hv : Channel.v r t p b (!b)<Channel.gauge p r b (Channel.v r t p b) := by
    unfold Channel.gauge linear
    linarith only [mul_lt_mul_of_pos_left hd.both.2 (prob_live hd.axis b).1]
  constructor
  · apply nonneg_of_mul_nonneg_left _ H.base.bpos
    linarith only [hm,(raw_low r H.adm p b).1]
  apply lt_of_mul_lt_mul_right _ H.base.bpos.le
  linarith only [hm,hu,hv,hi,hj]

lemma link (H : OneHigh.State r t p b x x s g k) (he : h=(g+k)/2) :
    den x s h*averageT r t p b=x*pre x s*Channel.a r t p b b := by
  have hh := H.link
  unfold OneHigh.massD TwoHigh.meanNum theta at hh
  apply mul_left_cancel₀ H.base.xpos.1.ne'
  rw [he];unfold den pre
  linarith only [hh]

lemma ratio_eq (H : OneHigh.State r t p b x x s g k) (he : h=(g+k)/2)
    (hm : u r t p b (!b)+Channel.v r t p b (!b)=2*a*back t p b r.teamᶜ) :
    den x s h * Channel.a r t p b (!b) =
      (x*(1-s)+2*(1-x)*a) * Channel.a r t p b b := by
  obtain ⟨_,e⟩ := H.entry
  have hf := H.base.axis_one e (!b)
  have hg : x*(1-x)*u r t p b (!b)+x*(1-x)*Channel.v r t p b (!b)=
      x*(1-x)*(2*a*back t p b r.teamᶜ) := by rw [←hm,mul_add]
  rw [add_assoc, hg] at hf
  have hx := H.base.xpos.1
  have hb := H.base.bpos
  have hr := link H he
  have hw : theta x x s=pre x s := by unfold theta pre;ring
  rw [hw] at hf
  have hv : 0<pre x s := hw ▸ H.base.dawn
  have hq : x*pre x s*Channel.a r t p b (!b) =
      (x*(1-s)+2*(1-x)*a)*averageT r t p b := by
    apply mul_right_cancel₀ (mul_pos hx hb).ne'
    linarith only [hf]
  apply mul_left_cancel₀ (mul_pos hx hv).ne'
  linarith only [congrArg (fun y => den x s h*y) hq,
    congrArg (fun y => (x*(1-s)+2*(1-x)*a)*y) hr]

lemma ratio_make (H : OneHigh.State r t p b x x s g k) (he : h=(g+k)/2)
    (hs : s<1)
    (hm : u r t p b (!b)+Channel.v r t p b (!b)=2*a*back t p b r.teamᶜ) :
    ∃ q, q∈Set.Ioo (0:ℝ) 1 ∧ Channel.a r t p b (!b)=q^2*Channel.a r t p b b ∧
      need x s h q=a*norm x := by
  have hx := H.base.xpos
  obtain ⟨hlo,hhi⟩ := lower_sum H hm
  have hh : x*s<h := by linarith only [he,H.extreme.1,H.extreme.2.1]
  have hd : 0<den x s h := add_pos (mul_pos hx.1 (sub_pos.mpr hs))
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (hlo.trans_lt (hhi.trans hh)))
  let P := x*(1-s)+2*(1-x)*a
  have hp : 0<P := add_pos_of_pos_of_nonneg (mul_pos hx.1 (sub_pos.mpr hs))
    (mul_nonneg (mul_pos (by norm_num) (sub_pos.mpr hx.2)).le hlo)
  have hl : P<den x s h := by
    unfold P den
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hhi.trans hh)
      (mul_pos (by norm_num) (sub_pos.mpr hx.2))) _
  let q := Real.sqrt (P/den x s h)
  have hq : q^2=P/den x s h := Real.sq_sqrt (div_pos hp hd).le
  have ha : den x s h*q^2=P := by rw [hq,mul_div_cancel₀ _ hd.ne']
  refine ⟨q,⟨Real.sqrt_pos.mpr (div_pos hp hd),
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hq,one_pow];exact (div_lt_one hd).mpr hl)⟩,?_,?_⟩
  · apply mul_left_cancel₀ hd.ne'
    rw [ratio_eq H he hm,←mul_assoc (den _ _ _) (q^2),ha]
  unfold P at ha
  unfold need norm
  linarith only [ha]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
