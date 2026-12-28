import GateOrder
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

def theta (x y s : ℝ) := 1-(x+y-1)*s
def J (x y s : ℝ) := dark x y (x*y*s)

lemma Booking.range (H : Booking r t p b x y s) : s ∈ Set.Ioc (0:ℝ) 1 := by
  have hz := mul_pos H.xpos.1 H.ypos.1
  exact ⟨pos_of_mul_pos_right H.hpos.1 hz.le,le_of_mul_le_mul_left
    (by rw [mul_one];exact H.hpos.2) hz⟩

lemma Booking.dawn (H : Booking r t p b x y s) : 0 < theta x y s := by
  unfold theta
  have hu := H.range
  have hh := mul_lt_mul_of_pos_right
    (show x+y-1 < 1 by linarith only [H.xpos.2,H.ypos.2]) hu.1
  linarith only [hh,hu.2]

lemma Booking.bright (H : Booking r t p b x y s) :
    gauge p r b (u r t p b)=y*s*back t p b r.teamᶜ := by
  apply mul_left_cancel₀ H.xpos.1.ne'
  rw [H.midX];ring

lemma Booking.dull (H : Booking r t p b x y s) :
    gauge p r b (v r t p b)=x*s*back t p b r.teamᶜ := by
  apply mul_left_cancel₀ H.ypos.1.ne'
  rw [H.midY];ring

lemma Booking.fee (H : Booking r t p b x y s) :
    (x+y-1)*s*back t p b r.teamᶜ ≤ gauge p r b (jointPay r t p b) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ H.bpos.le) H.joint
  rw [cost,div_mul_eq_mul_div]
  apply (le_div_iff₀ (span_pos H.xpos H.ypos)).mpr
  unfold span off
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr H.xpos.2.le)
    (sub_nonneg.mpr H.ypos.2.le)) H.range.1.le]

lemma Booking.axis_mean (H : Booking r t p b x y s) (e : Entries r t p b x y d) :
    d * averageT r t p b = (1-d)*theta x y s * back t p b r.teamᶜ := by
  apply mul_left_cancel₀ (mul_pos H.xpos.1 H.ypos.1).ne'
  have hh := e.first
  rw [H.midX] at hh
  have he := H.back
  unfold theta
  unfold dark span off at he
  linarith only [hh,H.front,he,congrArg (fun a => d*a) he,
    congrArg (fun a => d*a) H.front]

lemma Booking.axis_one (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    (c : Bool) :
    theta x y s * (x*y*a r t p b c)*back t p b r.teamᶜ =
      averageT r t p b * (x*y*(1-s)*back t p b r.teamᶜ +
        x*(1-y)*u r t p b c + y*(1-x)*v r t p b c) := by
  have hh := e.first
  rw [H.midX] at hh
  have he := e.axis c
  unfold span at he
  apply mul_left_cancel₀ (sub_pos.mpr e.dv.2).ne'
  linarith only [congrArg (fun a => a*(x*y*Channel.a r t p b c)) (H.axis_mean e),
    congrArg (fun a => averageT r t p b*a) hh,
    congrArg (fun a => averageT r t p b*a) he]

lemma Booking.bottom (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    (c : Bool) {z : ℝ} (hz : v r t p b c=z*back t p b r.teamᶜ) :
    (x*(1-s)+(1-x)*z)*averageT r t p b ≤ x*theta x y s * a r t p b c := by
  have hu : 0 ≤ u r t p b c :=
    avg_nonneg (fun j => mul_nonneg ((mode r e.adm b c).gx.range j).1 (raw_nn _ _ _ j)) _
  have hh := H.axis_one e c
  rw [hz] at hh
  apply le_of_mul_le_mul_left _ (mul_pos H.ypos.1 H.bpos)
  linarith only [hh,mul_nonneg H.apos.le (mul_nonneg
    (mul_nonneg H.xpos.1.le (sub_nonneg.mpr H.ypos.2.le)) hu)]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
