import EqualMoment
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x s h q y l m n d j z a v w : ℝ}

variable {τ B : ℝ}
lemma wing_cut (H : Hull x s h q)
    (hh : den x s h*τ=x*pre x s)
    (ht : τ∈Set.Ioo (0:ℝ) 1) (hb : 0<B)
    (ha : Pool.shade B (j*B) τ (x*x/τ)≤cash x s*B) :
    share x s h≤divide x s h*j := by
  have hp : Pool.shade B (j*B) τ (x*x/τ)=
      (1-x*x*(2-τ))*B-τ*(τ-x*x)*(j*B) := by
    have hz := ht.1
    unfold Pool.shade
    field_simp
  rw [hp] at ha
  have hw : x*x*(τ-1+2*(1-x)*s) ≤ τ*(τ-x*x)*j := by
    apply le_of_mul_le_mul_right _ hb
    unfold cash at ha
    linarith only [ha]
  apply le_of_mul_le_mul_left _ (mul_pos H.hx.1 H.hx.1)
  refine le_trans (b:=den x s h^2*(τ*(τ-x*x)*j)) ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left hw (sq_nonneg _))
    unfold share
    linarith only [congrArg (fun a => x*x*den x s h*a) hh]
  unfold divide
  linarith only [congrArg (fun a => a^2*j) hh,congrArg (fun a => x*x*den x s h*a*j) hh]

lemma Moments.large (P : Moments r t p b h q a d j m n) (H : Hull x s h q)
    (h1 : value 7=x*x*averageT r t p b)
    (h2 : value 7=cash x s*Solo.back t p b r.teamᶜ)
    (h3 : den x s h*averageT r t p b=x*pre x s*Channel.a r t p b b)
    (h4 : averageT r t p b∈Set.Ioo (0:ℝ) (Channel.a r t p b b)) :
    share x s h≤divide x s h*j := by
  let τ := averageT r t p b/Channel.a r t p b b
  have hτ : τ∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos h4.1 P.front,(div_lt_one P.front).mpr h4.2⟩
  have h0 : τ*Channel.a r t p b b=averageT r t p b :=
    div_mul_cancel₀ _ P.front.ne'
  have hh : den x s h*τ=x*pre x s := by
    apply mul_right_cancel₀ P.front.ne'
    rw [mul_assoc,h0,h3]
  have hu : x*x<τ := by
    apply lt_of_mul_lt_mul_left _ H.dpos.le
    rw [hh]
    linarith only [mul_pos H.hx.1 H.change]
  have hx : x*x/τ∈Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_pos H.hx.1 H.hx.1).le hτ.1.le,(div_lt_one hτ.1).mpr hu⟩
  have hr := Channel.mode r P.adm b b
  have hk (z : Roll) : pair (Channel.L r t b b) (Channel.R r t b b) z∈Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hr.gx.range z).1 (hr.gy.range z).1,
      mul_le_one₀ (hr.gx.range z).2 (hr.gy.range z).1 (hr.gy.range z).2⟩
  have hv : τ^2*(x*x/τ)*Channel.a r t p b b=value 7 := by
    rw [show τ^2*(x*x/τ)=x*x*τ by have ht := hτ.1;field_simp,
      mul_assoc,h0,h1]
  have ht : Pool.shade (Solo.back t p b r.teamᶜ) (jointPay r t p b b) τ (x*x/τ)≤value 7 :=
    Pool.wing_tight r t b p hk (Combined.weaken hr.private.1 hr.private.2)
      ⟨hτ.1.le,hτ.2.le⟩ hx hv
  rw [P.jh,h2] at ht
  exact wing_cut H hh hτ P.back ht

lemma Moments.small (P : Moments r t p b h q a d j m n) (H : Booking r t p b x x s) :
    2*a*(1+x)-2*x*s≤(1+x)*d := by
  have hv := (gauge_cap p r b (either_mono r P.adm p b)).1
  have h1 : Channel.gauge p r b (Channel.either r t p b) = Channel.gauge p r b (u r t p b)+
      Channel.gauge p r b (Channel.v r t p b)-Channel.gauge p r b (jointPay r t p b) := by
    unfold Channel.gauge linear Channel.either;ring
  rw [h1,H.bright,H.dull,Channel.either,P.low,P.dl] at hv
  have hc : (1+x)*cost x x=2 := by
    have h0 := span_pos H.xpos H.ypos
    unfold cost
    field_simp
    unfold off span; ring
  apply le_of_mul_le_mul_right _ P.back
  have hp := add_pos zero_lt_one H.xpos.1
  linarith only [mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left H.joint hp.le,
    congrArg (fun k => k*(x*x*s)*Solo.back t p b r.teamᶜ) hc]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Equal
