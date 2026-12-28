import ModePrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}
open TwoHigh (meanNum front slopeX slopeY goal gain)

structure Model (x y s h k z l m n : ℝ) : Prop where
  h0 : TwoHigh.Range x y s
  large : 31/100<s
  lo : y*s<h
  hi : h≤1
  lo' : x*s<k
  hi' : k≤1
  den : 0<meanNum x y s ∧ meanNum x y s<massD x y s h k
  hz : z∈Set.Ioo (0:ℝ) 1
  bands : z*k≤x*s ∧ z*h≤y*s
  hl : l∈Set.Icc (0:ℝ) 1
  hm : m∈Set.Ioc (0:ℝ) 1
  hn : n∈Set.Ioc (0:ℝ) 1
  hv : massD x y s h k*value 7=front x y s*m*l^2
  hw : value 7=J x y s*n*(1-l)^2
  cap : Cost x y s h k z m n
  over : (3-h)*(m*n)≤2

theorem State.model (H : State r t p b x y s h k) :
    ∃ m n, Model x y s h k (prob (p r.e) b) (rest t p b r.team) m n ∧
      a r t p b b=m*rest t p b r.team^2 ∧ back t p b r.teamᶜ=n*(1-rest t p b r.team)^2 := by
  have h0 := H.base.apos.trans H.above
  have h1 := (TwoHigh.a_less r H.adm p b b).trans (TwoHigh.raw_less r t p b)
  have h2 := TwoHigh.raw_less r t p (!b)
  rw [rest_flip _ _ _ r.team_card] at h2
  obtain ⟨m,hm,ha⟩ := TwoHigh.unit_factor h0 h1
  obtain ⟨n,hn,hb⟩ := TwoHigh.unit_factor H.base.bpos h2
  have hl := rest_nn t p (!b) r.team
  rw [rest_flip _ _ _ r.team_card] at hl
  obtain ⟨_,e⟩ := H.entry
  obtain ⟨hp,hq,hx,hy⟩ := H.extreme
  have hu := mul_pos (h0.trans_le h1) (H.base.bpos.trans_le h2)
  refine ⟨m,n,⟨⟨H.base.xpos,H.base.ypos,H.base.range,H.order⟩,H.base.large e H.order,
    hp,hx,hq,hy,H.positive,prob_live e.zv b,H.bands,⟨rest_nn _ _ _ _,sub_nonneg.mp hl⟩,
    hm,hn,?_,?_,?_,?_⟩,ha,hb⟩
  · have hh := H.link
    rw [ha] at hh
    rw [H.base.front,front]
    linarith only [congrArg (fun a => x*y*a) hh]
  · rw [H.base.back,hb,J,←mul_assoc (dark _ _ _)]
  · have hh := H.transfer
    dsimp only at hh
    rw [ha,hb] at hh
    unfold Cost
    apply le_of_mul_le_mul_right _ hu
    linarith only [hh]
  have hh := half r H.adm p b b H.ha
  rw [ha,hb] at hh
  apply le_of_mul_le_mul_right _ hu
  linarith only [hh]

lemma Model.positive (H : Model x y s h k z l m n) : 0<massD x y s h k :=
  H.den.1.trans H.den.2

lemma Model.jpos (H : Model x y s h k z l m n) : 0<J x y s := by
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (hv.trans_eq H.hw) (sq_nonneg _)) H.hn.1.le

lemma Model.obstruction (H : Model x y s h k z l m n) :
    619*massD x y s h k < 1000*gain x y s*(m*n) := by
  have ht : 128*value 7^2*massD x y s h k =
      gain x y s*(m*n)*(16*l^2*(1-l)^2) := by
    rw [sq]
    calc
      _ = 128*((massD x y s h k*value 7)*value 7) := by ring
      _ = 128*((front x y s*m*l^2)*(J x y s*n*(1-l)^2)) := by
        rw [H.hv];conv_lhs => arg 2;arg 2;rw [H.hw]
      _ = _ := by unfold gain;ring
  have hd : 619/1000 < 128*value 7^2 := lt_trans (by norm_num) necessary_product
  have hu : 16*l^2*(1-l)^2≤1 := by
    have hh : l*(1-l)≤1/4 := by linarith only [sq_nonneg (2*l-1)]
    linarith only [pow_le_pow_left₀ (mul_nonneg H.hl.1 (sub_nonneg.mpr H.hl.2)) hh 2]
  have hp : 0 < gain x y s*(m*n) :=
    mul_pos (mul_pos (mul_pos (by norm_num) H.h0.front_pos) H.jpos)
      (mul_pos H.hm.1 H.hn.1)
  linarith only [ht,mul_lt_mul_of_pos_right hd H.positive,
    mul_le_of_le_one_right hp.le hu]

lemma State.build (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b) :
    ∃ s h k, State r t p b (prob (p r.d) b) (prob (p r.f) b) s h k := by
  obtain ⟨w',ht',h'⟩ := H.replace ht
  have e := entries ht.admissible h' ht'
  obtain ⟨s,Hs⟩ := e.booking (h'.strict ht')
  obtain ⟨g,α,β,hd⟩ := H.direction ht Hs e
  exact ⟨s,u r t p b b/back t p b r.teamᶜ,v r t p b b/back t p b r.teamᶜ,
    ⟨α,β,g,hd⟩,⟨_,e⟩,ho,H.top ht,(div_mul_cancel₀ _ Hs.bpos.ne').symm,
    (div_mul_cancel₀ _ Hs.bpos.ne').symm⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
