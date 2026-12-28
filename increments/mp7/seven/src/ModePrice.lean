import OneHighFee
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

open TwoHigh (meanNum front slopeX slopeY goal gain)
variable {α β g : ℝ}

def massD (x y s h k : ℝ) := x*y*(1-s)+x*(1-y)*h+y*(1-x)*k
def levy (x y s h k z : ℝ) :=
  (3*massD x y s h k+5*meanNum x y s-8*massD x y s h k*z)*(3-(x+y)*s-(3-h-k)*z)
def Cost (x y s h k z m n : ℝ) :=
  levy x y s h k z*(m*n)≤9*massD x y s h k*(1-z)^2

structure State (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y s h k : ℝ) : Prop where
  optimal : ∃ α β g, Direction r t p b x y s g α β
  entry : ∃ w, Entries r t p b x y w
  order : x≤y
  above : averageT r t p b<a r t p b b
  ha : u r t p b b=h*back t p b r.teamᶜ
  hb : v r t p b b=k*back t p b r.teamᶜ

lemma State.base (H : State r t p b x y s h k) : Booking r t p b x y s := by
  obtain ⟨_,_,_,hd⟩ := H.optimal
  exact hd.base

lemma State.adm (H : State r t p b x y s h k) : Admissible t := by
  obtain ⟨_,he⟩ := H.entry
  exact he.adm

lemma State.extreme (H : State r t p b x y s h k) : y*s<h ∧ x*s<k ∧ h≤1 ∧ k≤1 := by
  obtain ⟨α,β,g,hd⟩ := H.optimal
  obtain ⟨ha,hb⟩ := TwoHigh.u_less r H.adm p b b
  refine ⟨lt_of_mul_lt_mul_right ?_ H.base.bpos.le,lt_of_mul_lt_mul_right ?_ H.base.bpos.le,
    le_of_mul_le_mul_right ?_ H.base.bpos,le_of_mul_le_mul_right ?_ H.base.bpos⟩
  · rw [←H.ha,hd.lift]
    exact lt_mul_of_one_lt_right (mul_pos (mul_pos H.base.ypos.1 H.base.range.1) H.base.bpos)
      (lt_add_of_pos_right _ (mul_pos hd.strict.1 hd.up))
  · rw [←H.hb,hd.more]
    exact lt_mul_of_one_lt_right (mul_pos (mul_pos H.base.xpos.1 H.base.range.1) H.base.bpos)
      (lt_add_of_pos_right _ (mul_pos hd.strict.2.1 hd.up))
  · rwa [←H.ha,one_mul]
  rwa [←H.hb,one_mul]

lemma State.link (H : State r t p b x y s h k) :
    massD x y s h k*averageT r t p b=meanNum x y s*a r t p b b := by
  obtain ⟨w,he⟩ := H.entry
  have hy := H.base.axis_one he b
  rw [H.ha,H.hb] at hy
  apply mul_right_cancel₀ H.base.bpos.ne'
  unfold massD meanNum
  linarith only [hy]

lemma State.bands (H : State r t p b x y s h k) :
    prob (p r.e) b*k ≤ x*s ∧ prob (p r.e) b*h ≤ y*s := by
  have he := H.base.bright
  have hf := H.base.dull
  unfold Channel.gauge linear at he hf
  rw [H.ha] at he
  rw [H.hb] at hf
  have h0 := sub_nonneg.mpr (prob_range (p r.e) b).2
  have hu : 0≤u r t p b (!b) := avg_nonneg
    (fun z => mul_nonneg ((mode r H.adm b (!b)).gx.range z).1 (raw_nn _ _ _ z)) _
  have hv : 0≤v r t p b (!b) := avg_nonneg
    (fun z => mul_nonneg ((mode r H.adm b (!b)).gy.range z).1 (raw_nn _ _ _ z)) _
  constructor <;> apply le_of_mul_le_mul_right ?_ H.base.bpos
  · linarith only [hf,mul_nonneg h0 hv]
  linarith only [he,mul_nonneg h0 hu]

lemma State.positive (H : State r t p b x y s h k) :
    0<meanNum x y s ∧ meanNum x y s < massD x y s h k := by
  have hh : 0<meanNum x y s := mul_pos (mul_pos H.base.xpos.1 H.base.ypos.1) H.base.dawn
  refine ⟨hh,lt_of_mul_lt_mul_right ?_ H.base.apos.le⟩
  rw [H.link]
  exact mul_lt_mul_of_pos_left H.above hh

theorem State.transfer (H : State r t p b x y s h k) :
    let z := prob (p r.e) b
    let l := rest t p b r.team
    levy x y s h k z*(a r t p b b*back t p b r.teamᶜ) ≤
      9*massD x y s h k*(1-z)^2*(l^2*(1-l)^2) := by
  let z := prob (p r.e) b
  let l := rest t p b r.team
  let A := a r t p b b
  let B := back t p b r.teamᶜ
  let D := massD x y s h k
  have h1 : (3*D+5*meanNum x y s-8*D*z)*A=
      D*(1-z)*(3*A+5*a r t p b (!b)) := by
    have hf := H.link
    unfold averageT Channel.gauge linear at hf
    unfold A z D
    linarith only [hf]
  have h2 : (3-(x+y)*s-(3-h-k)*z)*B=(1-z)*(3*B-u r t p b (!b)-v r t p b (!b)) := by
    have hi := H.base.bright
    have hj := H.base.dull
    unfold Channel.gauge linear at hi hj
    rw [H.ha] at hi
    rw [H.hb] at hj
    unfold B z
    linarith only [hi,hj]
  have hd : 0<D := H.positive.1.trans H.positive.2
  change ((3*D+5*meanNum x y s-8*D*z)*(3-(x+y)*s-(3-h-k)*z))*(A*B)≤9*D*(1-z)^2*(l^2*(1-l)^2)
  rw [←mul_mul_mul_comm,h1,h2]
  have h3 := mul_le_mul_of_nonneg_left (TwoHigh.charge r H.adm p b)
    (mul_nonneg hd.le (sq_nonneg (1-z)))
  unfold A B l
  linarith only [h3]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
