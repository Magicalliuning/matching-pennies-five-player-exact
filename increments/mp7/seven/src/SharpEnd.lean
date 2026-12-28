import TiltVote
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
noncomputable section

lemma budget_core {d m u z : ℝ} (hd : 1/8 ≤ d) (_hd' : d ≤ 1/4)
    (hm : 0 ≤ m) (_hm' : m ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hv : 9/64 ≤ d+u/4)
    (he : 1-2*m+4*m*d-m*(m-4*d)/4-5*z ≤ 4*u) :
    3/4 ≤ d+32/5*d*m+28/5*u+18/5*z := by
  rcases le_total (17/25) m with h|h
  · rcases le_total d (9/64) with h0|h0
    · linarith only [mul_le_mul_of_nonneg_left h (by linarith only [hd] : 0 ≤ d),hv,h0,hz]
    · linarith only [mul_le_mul h0 h (by norm_num) (by linarith only [hd]),h0,hu,hz]
  · have hf : 0 ≤ 9/64-1/20+(99/10*(9/64)-7/5)*m-7*m^2/40 := by
      linarith only [h,pow_le_pow_left₀ hm h 2]
    have hg : 0 ≤ d-1/20+(99/10*d-7/5)*m-7*m^2/40+14/5*u := by
      rcases le_total d (9/64) with h0|h0
      · linarith only [hf,hv,h0,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h0)]
      · linarith only [hf,hu,h0,mul_le_mul_of_nonneg_right h0 hm]
    linarith only [hg,he,hz]

lemma budget_conclusion {d m u z g l : ℝ} (hd : 1/8 ≤ d) (hd' : d ≤ 1/4)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hv : 9/64 ≤ d+u/4)
    (he : 1-2*m+4*m*d-m*(m-4*d)/4-5*z ≤ 4*u)
    (hg : g=(1-2*d)^2-z)
    (hl : l ≤ 1-4*d*m*(1-4*d)-16*d*(1-d)*u-(1-4*d*m)*z) :
    g + 8/5*l ≤ 37/20 := by
  have hk := budget_core hd hd' hm hm' hu hz hv he
  have h1 : (28/5)*(1-4*d) ≤ 128/5*d*(1-d) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 7/4-d by linarith only [hd'])]
  have h2 : 18/5*(1-4*d) ≤ 13/5-32/5*d*m := by
    linarith only [hd,mul_le_mul_of_nonneg_left hm' (show 0 ≤ d by linarith only [hd])]
  linarith only [hg,hl,mul_le_mul_of_nonneg_right hk (show 0 ≤ 1-4*d by linarith only [hd']),
    mul_le_mul_of_nonneg_right h1 hu,mul_le_mul_of_nonneg_right h2 hz]

namespace Signal
variable (s : Signal)
def Direction : Prop := 9/64 ≤ s.p*(1-s.p)*((1-s.a)*(1-s.c))
def g2 := 4*s.U*s.rev.U
def l2 := 4*s.op*s.rev.op

lemma direction_rev (h : s.Direction) : s.rev.Direction := by
  simp only [Direction,rev,sub_sub_cancel]
  unfold Direction at h
  linarith only [h]

lemma w_dir (h : s.Direction) : 9/64 ≤ s.p*(1-s.p)*(1-s.c) := by
  unfold Direction at h
  linarith only [h,mul_nonneg (mul_nonneg (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))
    s.ha) (sub_nonneg.mpr s.wc)]

lemma open_dir (h : s.Direction) : s.p ∈ Set.Ioo (0:ℝ) 1 := by
  have hp := (s.w_dir h).trans
    (mul_le_of_le_one_right (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)) (sub_le_self _ s.hc))
  constructor
  · nlinarith only [hp,sq_nonneg s.p]
  · nlinarith only [hp,sq_nonneg (1-s.p)]

lemma w_dir_pos (h : s.Direction) : 0 < 1-s.c :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/64) (s.w_dir h))
    (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))

lemma cost_high (h : s.Direction) : 1/8 ≤ s.cost := by
  let t := s.p*(1-s.p)
  have ht : 0 ≤ t := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  have hl : t ≤ 1/4 := by unfold t; nlinarith only [sq_nonneg (2*s.p-1)]
  have hu : (1-s.a)*(1-s.c) ≤ (1+s.m)^2/4 := by
    rw [show 1+s.m = (1-s.a)+(1-s.c) by linarith only [s.sum]]
    nlinarith only [sq_nonneg ((1-s.a)-(1-s.c))]
  have h0 : 9/64 ≤ t*((1+s.m)^2/4) := h.trans (mul_le_mul_of_nonneg_left hu ht)
  have h1 : t*s.m^2 ≤ 1/4 :=
    le_trans (mul_le_of_le_one_right ht (pow_le_one₀ s.hm s.wm)) hl
  have h2 : 9/64 ≤ (1/4+t*s.m)^2 := by
    linarith only [h0,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]
  change 1/8 ≤ t*s.m
  by_contra! hn
  have h3 := pow_lt_pow_left₀ (add_lt_add_right hn (1/4:ℝ))
    (add_nonneg (by norm_num : (0:ℝ)≤1/4) (mul_nonneg ht s.hm)) (by decide : 2 ≠ 0)
  linarith only [h2,h3]

lemma cost_low : s.cost ≤ 1/4 :=
  (mul_le_of_le_one_right (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)) s.wm).trans
    (by nlinarith only [sq_nonneg (2*s.p-1)])

lemma dir_umean (h : s.Direction) : 0 < s.U ∧ 0 < s.mean ∧ 0 < s.op := by
  have hp := (s.open_dir h).1
  have hm : 0 < s.m := by
    refine s.hm.lt_of_ne fun he => ?_
    have h0 := s.cost_high h
    unfold cost at h0
    rw [← he,mul_zero] at h0
    norm_num at h0
  have he := add_pos_of_nonneg_of_pos s.ha (mul_pos (pow_pos hp 2) hm)
  have hv : 0 < s.mean := add_pos_of_nonneg_of_pos s.ha (mul_pos hp hm)
  refine ⟨he,hv,lt_of_lt_of_le (show 0 < s.U from he) ?_⟩
  rw [s.U_sub,op]
  apply sub_le_sub_left
  rw [div_le_iff₀ hv]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hp.le hm.le)) s.cost_nn

lemma dir_g (h : s.Direction) : s.g2 ≤ 9/16 := by
  have h2 : s.U+s.rev.U ≤ 3/4 := by rw [s.U_sum];linarith only [s.cost_high h]
  unfold g2
  nlinarith only [sq_nonneg (s.U-s.rev.U),pow_le_pow_left₀ (add_nonneg s.U_nn s.rev.U_nn) h2 2]

lemma mean_op (h : s.Direction) : s.mean*s.op=s.mean^2-s.cost*s.a := by
  unfold op
  rw [mul_sub,mul_div_cancel₀ _ (s.dir_umean h).2.1.ne']
  ring

lemma interaction :
    s.a*s.rev.mean^2+s.c*s.mean^2 = s.a*s.c+s.m*(s.mean*s.rev.mean-s.cost) ∧
    0 ≤ s.mean*s.rev.mean-s.cost := by
  have h1 : s.mean*s.rev.mean-s.cost =
      s.a*s.c+(1-s.p)^2*s.a*s.m+s.p^2*s.c*s.m := by
    have h0 : s.c = 1-s.a-s.m := by linarith only [s.sum]
    simp only [mean,rev,cost,h0]
    ring
  refine ⟨?_,h1.ge.trans' ?_⟩
  · have h0 : s.c = 1-s.a-s.m := by linarith only [s.sum]
    simp only [mean,rev,cost,h0]
    ring
  · have h2 := s.ha
    have h3 := s.hc
    have h4 := s.hm
    positivity

lemma dir_l (h : s.Direction) :
    s.l2 ≤ 1-4*s.cost*s.m*(1-4*s.cost)-16*s.cost*(1-s.cost)*(s.a*s.c)-
      (1-4*s.cost*s.m)*(2*s.mean-1)^2 := by
  let z := s.mean*s.rev.mean
  have hz : 4*z = 1-(2*s.mean-1)^2 := by
    unfold z
    rw [show s.rev.mean = 1-s.mean by linarith only [s.mean_sum]]
    ring
  have h0 := s.cost_nn
  have h1 := s.ha
  have h2 := s.hc
  have h3 := s.hm
  let T := (1-s.cost)*s.a*s.c + s.m*(z-s.cost)
  have ht : 0 ≤ T :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith only [s.cost_low]) h1) h2)
      (mul_nonneg h3 s.interaction.2)
  have he : z * s.l2 = 4*z^2-4*s.cost*T := by
    have hx := s.mean_op h
    have hy := s.rev.mean_op (s.direction_rev h)
    rw [s.cost_same] at hy
    change s.rev.mean*s.rev.op = s.rev.mean^2 - s.cost*s.c at hy
    unfold z T l2
    linarith only [congrArg₂ (fun a b : ℝ => a*b) hx hy,
      congrArg (fun y : ℝ => y*s.cost) s.interaction.1]
  have hl : s.l2 ≤ 4*z-16*s.cost*T := by
    have hp : 0 < z := mul_pos (s.dir_umean h).2.1 (s.rev.dir_umean (s.direction_rev h)).2.1
    apply le_of_mul_le_mul_left _ hp
    have hz0 : 0 ≤ 1-4*z := by linarith only [hz,sq_nonneg (2*s.mean-1)]
    linarith only [he,mul_nonneg (mul_nonneg h0 ht) hz0]
  unfold T at hl
  linarith only [hl,hz,congrArg (fun u : ℝ => u*s.cost*s.m) hz]

theorem end_convex (h : s.Direction) : s.g2+8/5*s.l2 ≤ 37/20 := by
  apply budget_conclusion (s.cost_high h) s.cost_low s.hm s.wm (mul_nonneg s.ha s.hc)
    (sq_nonneg (2*s.mean-1)) _ _ _ (s.dir_l h)
  · have hs := mul_le_mul_of_nonneg_right
      (show s.p*(1-s.p) ≤ 1/4 by nlinarith only [sq_nonneg (2*s.p-1)]) (mul_nonneg s.ha s.hc)
    unfold cost
    unfold Direction at h
    linarith only [h,hs,congrArg (fun u : ℝ => u*(s.p*(1-s.p))) s.sum]
  · have h0 : s.c = 1-s.a-s.m := by linarith only [s.sum]
    simp only [cost,mean,h0]
    linarith only [sq_nonneg (s.m*(2*s.p-1)/2+2*(2*(s.a+s.p*s.m)-1))]
  · unfold g2
    linarith only [congrArg (fun u : ℝ => u^2) s.U_sum,congrArg (fun u : ℝ => u^2) s.U_diff]

end Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
