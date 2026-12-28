import GateLimits
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

def curve (x y s z : ℝ) := x*theta x y s+3*(x*(1-s)+(1-x)*z)
def budgetLow (s z : ℝ) := 5-3*s-2*z
def score (x y s z : ℝ) := curve x y s z*budgetLow s z

lemma Booking.prescale (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    {z : ℝ} (hz : v r t p b (!b)=z*back t p b r.teamᶜ) :
    curve x y s z * averageT r t p b ≤
      x*theta x y s*(avg p (raw t b r.teamᶜ)+3*a r t p b (!b)) := by
  unfold curve
  linarith only [mul_le_mul_of_nonneg_left (average_le r e.adm p b) (mul_pos H.xpos.1 H.dawn).le,
    H.bottom e _ hz]

lemma Booking.discount (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    {z : ℝ} (hz : v r t p b (!b)=z*back t p b r.teamᶜ) :
    budgetLow s z*back t p b r.teamᶜ ≤
      5*(back t p b r.teamᶜ-3/5*u r t p b (!b)-v r t p b (!b)+3/5*jointPay r t p b (!b)) := by
  have hg := H.common e
  unfold either at hg
  unfold budgetLow
  linarith only [hg,hz]

lemma Booking.score_bound (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    {z : ℝ} (hr : z∈Set.Icc (0:ℝ) (x*s)) (hz : v r t p b (!b)=z*back t p b r.teamᶜ) :
    16*averageT r t p b*back t p b r.teamᶜ*score x y s z ≤ 5*x*theta x y s := by
  have hc := mode r e.adm b (!b)
  have h4 : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  have h1 : 16*(avg p (raw t b r.teamᶜ)+3*a r t p b (!b))*
      (back t p b r.teamᶜ-3/5*u r t p b (!b)-v r t p b (!b)+3/5*jointPay r t p b (!b))≤1 :=
    enhanced t p b h4 hc.gx.1 hc.gy.1 (hc.independent p) hc.private.1 hc.private.2
  have h2 : 0 ≤ budgetLow s z := by
    have hh := mul_le_one₀ H.xpos.2.le H.range.1.le H.range.2
    unfold budgetLow;linarith only [hr.2,hh,H.range.2]
  have h3 : 0 ≤ curve x y s z := by
    have hl := H.xpos.1
    have hh := H.dawn
    have he := sub_nonneg.mpr H.range.2
    have hf := sub_nonneg.mpr H.xpos.2.le
    have hg := hr.1
    unfold curve;positivity
  have ha := H.prescale e hz
  have hu := mul_le_mul ha (H.discount e hz) (mul_nonneg h2 H.bpos.le)
    ((mul_nonneg h3 H.apos.le).trans ha)
  unfold score
  linarith only [hu,mul_le_mul_of_nonneg_left h1 (mul_pos H.xpos.1 H.dawn).le]

lemma Booking.necessary (H : Booking r t p b x y s) (e : Entries r t p b x y d) :
    ∃ z, z ∈ Set.Icc (0:ℝ) (x*s) ∧
      619*score x y s z < 40000*x*(x*y)*J x y s*theta x y s := by
  obtain ⟨z,hr,hz⟩ := H.second e
  refine ⟨z,hr,?_⟩
  have hp : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have hj : 0 < J x y s := pos_of_mul_pos_left (hp.trans_eq H.back) H.bpos.le
  have h1 : 128*value 7^2*score x y s z ≤ 40*x*(x*y)*J x y s*theta x y s := by
    rw [sq]
    conv_lhs => arg 1;arg 2;arg 1;rw [H.front]
    conv_lhs => arg 1;arg 2;arg 2;rw [H.back]
    change 128*(x*y*_* (J x y s * _))*_ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (H.score_bound e hr hz)
      (mul_pos (mul_pos H.xpos.1 H.ypos.1) hj).le]
  rcases le_or_gt (score x y s z) 0 with h0|h0
  · have hx := H.xpos.1
    have hy := H.ypos.1
    have ht := H.dawn
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h0) (by positivity)
  have he : 619/1000 < 128*value 7^2 := lt_trans (by norm_num) necessary_product
  linarith only [h1,mul_lt_mul_of_pos_right he h0]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
