import ArmAverage
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {s w x y : ℝ}

def limit (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (y : ℝ) :=
  let B := back t p b r.teamᶜ
  let U := u r t p b
  let V := v r t p b
  let W := Channel.gauge p r b V
  let Z := Channel.gauge p r b U
  let H := U b
  let L₀ := V (!b)
  let e := (1-y)^2
  Vlo*((B-H)*W+(H-Z)*L₀) ≤ e*(B*W) ∧
  Vlo*(B-H) ≤ e*B ∧
  3*Vlo*L₀ ≤ 100*e*W

lemma identity (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :
    moment r t p b = u r t p b b*Channel.gauge p r b (v r t p b) -
      (u r t p b b-Channel.gauge p r b (u r t p b))*v r t p b (!b) := by
  unfold moment Channel.gauge linear
  ring

lemma loss_algebra {B H Z W L₀ e f : ℝ}
    (hb : 0<B) (hw : 0<W) (hl : L₀∈Set.Icc (0:ℝ) W) (hh : H∈Set.Icc Z B)
    (hz : 100*Z<97*B) (he : Vlo*(1-f)≤e*B)
    (hc : (f-1+B)*W≤H*W-(H-Z)*L₀) :
    Vlo*((B-H)*W+(H-Z)*L₀) ≤ e*(B*W) ∧
    Vlo*(B-H) ≤ e*B ∧
    3*Vlo*L₀ ≤ 100*e*W := by
  have hv : 0<Vlo := by norm_num [Vlo]
  have h1 : Vlo*((B-H)*W+(H-Z)*L₀) ≤ e*(B*W) := by
    linarith only [mul_le_mul_of_nonneg_left hc hv.le,mul_le_mul_of_nonneg_right he hw.le]
  refine ⟨h1,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hw
    linarith only [h1,mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hh.1)) hl.1]
  apply le_of_mul_le_mul_left _ hb
  linarith only [h1,mul_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hh.2)) (sub_nonneg.mpr hl.2),
    mul_le_mul_of_nonneg_right hz.le (mul_nonneg hv.le hl.1)]

lemma loss (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s) :
    limit r t p b (prob (p r.f) b) := by
  let x := prob (p r.d) b
  let y := prob (p r.f) b
  let B := back t p b r.teamᶜ
  have h0 : Vlo≤span x y*B := by
    refine lower_numeric.le.trans (S.back.trans_le ?_)
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (mul_nonneg (off_pos S.xpos S.ypos).le S.hpos.1.le)) S.bpos.le
  have he : Vlo*(1-Solo.floor x y)≤(1-y)^2*B := by
    have hs : span x y*(1-Solo.floor x y)=(1-y)^2 := by
      unfold Solo.floor
      rw [sub_sub_cancel,mul_div_cancel₀ _ (span_pos S.xpos S.ypos).ne']
    linarith only [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr (floor_unit S.xpos S.ypos).2),
      congrArg (fun a => a*B) hs]
  obtain ⟨w',ht',h'⟩ := H.replace ht
  have e := entries ht.admissible h' ht'
  obtain ⟨_,_,_,hd⟩ := H.direction ht S e
  have hv : 0<Channel.gauge p r b (v r t p b) := by
    rw [S.dull]
    exact mul_pos (mul_pos S.xpos.1 S.range.1) S.bpos
  have hl := (gauge_cap p r b hd.both.2.le).1
  have hp := (gauge_cap p r b hd.both.1.le).2
  have hn : 0≤v r t p b (!b) := (point r ht.admissible p b (!b)).1
  have hh := (TwoHigh.u_less r ht.admissible p b b).1
  have hg := (weighted ht.admissible S).1
  rw [identity] at hg
  exact loss_algebra S.bpos hv ⟨hn,hl⟩ ⟨hp,hh⟩ (Extreme.cap_mean H ht)
    he hg

theorem extreme (H : Live p t r b) (ht : Least p t (value 7) w)
    (hy : 49/50≤prob (p r.f) b) :
    994*back t p b r.teamᶜ < 1000*u r t p b b ∧
    5*v r t p b (!b)<Channel.gauge p r b (v r t p b) := by
  obtain ⟨w',ht',h'⟩ := H.replace ht
  obtain ⟨s,S⟩ := (entries ht.admissible h' ht').booking (h'.strict ht')
  obtain ⟨_,h1,h2⟩ := loss H ht S
  have hu : (1-prob (p r.f) b)^2≤(1/50:ℝ)^2 := pow_le_pow_left₀
    (sub_nonneg.mpr S.ypos.2.le) (by linarith only [hy]) 2
  have hv : 0<Channel.gauge p r b (v r t p b) := by
    rw [S.dull];exact mul_pos (mul_pos S.xpos.1 S.range.1) S.bpos
  unfold Vlo at h1 h2
  constructor
  · linarith only [h1,S.bpos,mul_le_mul_of_nonneg_right hu S.bpos.le]
  linarith only [h2,hv,mul_le_mul_of_nonneg_right hu hv.le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
