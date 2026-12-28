import ExtremePrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {s w x y j : ℝ}

namespace Extreme
def mixed (r : Triangle) (t : Tab) (p : Bias) (b : Bool) : Kernel :=
  fun z => Channel.gauge p r b (fun c => R r t b c z)

lemma mixed_pay (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :
    Soft.pay t p c r.teamᶜ (mixed r t p b)=
      Channel.gauge p r b (fun e => Soft.pay t p c r.teamᶜ (R r t b e)) := by
  unfold Soft.pay mixed Channel.gauge linear
  simp only [add_mul,mul_assoc,avg_add,avg_left]

lemma mixed_bright (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    averageT r t p b≤Soft.pay t p b r.teamᶜ (mixed r t p b) := by
  rw [mixed_pay]
  apply gauge_lower
  intro c
  unfold a head Soft.pay
  apply avg_mono
  intro z
  have M := mode r ht b c
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (M.gy.range z).1
    (M.gx.range z).2) (raw_nn _ _ _ _)

lemma restrict (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s)
    (h : 97/100≤prob (p r.f) b*s) :
    Petal.Restricted p t r.j r.teamᶜ b (mixed r t p b) (prob (p r.d) b*s)
      (delta (prob (p r.d) b)) := by
  have he (c : Bool) : Uses (star r.j) (R r t b c) :=
    (mode r ht.admissible b c).right.weaken (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.1⟩)
  refine ⟨ht.admissible,by simp [Triangle.team],by rw [Finset.card_compl,r.team_card];rfl,
    ?_,?_,S.bpos,?_,limited H ht S h,div_nonneg (mul_nonneg (by norm_num) S.xpos.1.le)
      (mul_pos (by norm_num) (sub_pos.mpr S.xpos.2)).le⟩
  · intro z q hq
    unfold mixed
    exact congrArg (Channel.gauge p r b) (funext fun c => he c _ _ hq)
  · intro z
    have hu (c : Bool) : R r t b c z∈Set.Icc (0:ℝ) 1 := (mode r ht.admissible b c).gy.range z
    unfold mixed
    constructor
    · exact (gauge_average p r b (fun _ => (0:ℝ)) (fun _ => rfl)).ge.trans
        (gauge_lower (fun c => (hu c).1) p r b)
    exact (gauge_lower (fun c => (hu c).2) p r b).trans_eq
      (gauge_average p r b (fun _ => (1:ℝ)) (fun _ => rfl))
  rw [mixed_pay]
  exact S.dull

theorem trigger (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s) :
    prob (p r.f) b*s<97/100 := by
  by_contra! h
  have h1 := compare S.xpos (mul_le_of_le_one_right S.xpos.1.le S.range.2) (restrict H ht S h)
  have h2 := mixed_bright r ht.admissible p b
  have hj : 0<J (prob (p r.d) b) (prob (p r.f) b) s :=
    pos_of_mul_pos_left ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq S.back) S.bpos.le
  have h3 := gain_bound S.xpos S.ypos S.range h hj
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos (Gpos S.xpos) S.bpos).le
  have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos S.apos S.bpos).le
  have h6 := lt_trans (by norm_num : (619/1000:ℝ)<6191442904430897288/(10:ℝ)^19)
    necessary_product
  rw [sq] at h6
  conv_rhs at h6 => arg 2;arg 1;rw [S.front]
  conv_rhs at h6 => arg 2;arg 2;rw [S.back]
  unfold J at h5
  linarith only [h1,h4,h5,h6]

/-- Arbitrary biases, either ordering. Conditioning is on opposite
unanimity of the four outside players. -/
theorem cap_mean (H : Live p t r b) (ht : Least p t (value 7) w) :
    100*Channel.gauge p r b (u r t p b)<97*back t p b r.teamᶜ := by
  obtain ⟨w',ht',h'⟩ := H.replace ht
  obtain ⟨s,S⟩ := (entries ht.admissible h' ht').booking (h'.strict ht')
  rw [S.bright]
  linarith only [mul_lt_mul_of_pos_right (trigger H ht S) S.bpos]

end Extreme

def LightTips (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    100*Channel.gauge p r b (u r t p b)<97*back t p b r.teamᶜ

theorem seven_light_iff (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → AvoidBox p t → LightTips p t →
            m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh hu he' hs ha _ =>
      (seven_box_iff hj he).mp hall p t m w h h' hn hh hu he' hs ha
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hj he hn) (remaining_tip h hj he hn)
      (h.narrow hj he hn) (h.hard_tips hj he hn) (h.tall_tip hj he hn)
      (h.unequal_tip hj he hn) (h.screened hj he hn) (h.avoid_box hj he hn)
      (fun _ _ H => Extreme.cap_mean H h))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
