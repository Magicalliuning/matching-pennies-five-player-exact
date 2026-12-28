import WedgePoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
noncomputable section

/-- Bias of a bit, and probabilities of constant 1, copy and constant 0
as the other inputs of one player vary independently of that bit. -/
structure Signal where
  p : ℝ
  a : ℝ
  m : ℝ
  c : ℝ
  hp : p ∈ Set.Icc (0:ℝ) 1
  ha : 0 ≤ a
  hm : 0 ≤ m
  hc : 0 ≤ c
  sum : a+m+c=1

namespace Signal
variable (s : Signal)

def rev : Signal where
  p := 1-s.p
  a := s.c
  m := s.m
  c := s.a
  hp := ⟨sub_nonneg.mpr s.hp.2,sub_le_self _ s.hp.1⟩
  ha := s.hc
  hm := s.hm
  hc := s.ha
  sum := by linarith only [s.sum]

lemma invol : s.rev.rev = s := by
  cases s
  simp [rev]

def mean := s.a + s.p*s.m
def cost := s.p*(1-s.p)*s.m
def U := s.a + s.p^2*s.m
def op := s.mean - s.cost*s.a/s.mean
def Large : Prop := 4/27 ≤ s.p*(1-s.p)*((1-s.a)*(1-s.c))

lemma wa : s.a ≤ 1 := by linarith only [s.sum,s.hm,s.hc]
lemma wm : s.m ≤ 1 := by linarith only [s.sum,s.ha,s.hc]
lemma wc : s.c ≤ 1 := by linarith only [s.sum,s.ha,s.hm]

lemma mean_sum : s.mean + s.rev.mean = 1 := by
  unfold mean
  dsimp [rev]
  linarith only [s.sum]
lemma cost_same : s.rev.cost = s.cost := by
  simp [rev,cost,mul_comm]
lemma U_sub : s.U = s.mean - s.cost := by unfold U mean cost;ring
lemma U_nn : 0 ≤ s.U := add_nonneg s.ha (mul_nonneg (sq_nonneg _) s.hm)
lemma U_sum : s.U + s.rev.U = 1-2*s.cost := by
  rw [s.U_sub,s.rev.U_sub,s.cost_same]
  linarith only [s.mean_sum]
lemma U_diff : s.U - s.rev.U = 2*s.mean-1 := by
  rw [s.U_sub,s.rev.U_sub,s.cost_same]
  linarith only [s.mean_sum]

lemma mean_nn : 0 ≤ s.mean := add_nonneg s.ha (mul_nonneg s.hp.1 s.hm)
lemma cost_nn : 0 ≤ s.cost := mul_nonneg (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)) s.hm
lemma op_le : s.op ≤ s.mean := sub_le_self _
  (div_nonneg (mul_nonneg s.cost_nn s.ha) s.mean_nn)
lemma op_nn : 0 ≤ s.op := by
  have ha : s.a ≤ s.mean := le_add_of_nonneg_right (mul_nonneg s.hp.1 s.hm)
  rcases s.mean_nn.eq_or_lt with h|h
  · unfold op
    rw [← h,div_zero,sub_zero]
  have hc : s.cost ≤ s.mean := sub_nonneg.mp (s.U_sub ▸ s.U_nn)
  unfold op
  apply sub_nonneg.mpr
  rw [div_le_iff₀ h]
  exact mul_le_mul hc ha s.ha h.le

lemma large_rev (hs : s.Large) : s.rev.Large := by
  unfold Large at *
  simp only [rev,sub_sub_cancel]
  linarith only [hs]

lemma large_p (hs : s.Large) : 4/27 ≤ s.p*(1-s.p) := by
  exact hs.trans (mul_le_of_le_one_right (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))
    (mul_le_one₀ (sub_le_self _ s.ha) (sub_nonneg.mpr s.wc) (sub_le_self _ s.hc)))

lemma large_open (hs : s.Large) : s.p ∈ Set.Ioo (0:ℝ) 1 := by
  have h := s.large_p hs
  constructor
  · nlinarith only [h,sq_nonneg s.p]
  · nlinarith only [h,sq_nonneg (1-s.p)]

lemma large_w (hs : s.Large) : 4/27 ≤ s.p*(1-s.p)*(1-s.c) := by
  unfold Large at hs
  linarith only [hs,mul_nonneg (mul_nonneg (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))
    s.ha) (sub_nonneg.mpr s.wc)]

lemma cost_large (hs : s.Large) : 2/15 ≤ s.cost := by
  let t := s.p*(1-s.p)
  have ht : 0 ≤ t := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  have hl : t ≤ 1/4 := by unfold t; nlinarith [sq_nonneg (2*s.p-1)]
  have hsum : (1-s.a)+(1-s.c)=1+s.m := by linarith only [s.sum]
  have hu : (1-s.a)*(1-s.c) ≤ (1+s.m)^2/4 := by
    rw [← hsum]
    nlinarith only [sq_nonneg ((1-s.a)-(1-s.c))]
  have h0 : 4/27 ≤ t*((1+s.m)^2/4) := hs.trans (mul_le_mul_of_nonneg_left hu ht)
  have h1 : t*s.m^2 ≤ 1/4 :=
    le_trans (mul_le_of_le_one_right ht (pow_le_one₀ s.hm s.wm)) hl
  have h2 : 4/27 ≤ (1/4+t*s.m)^2 := by
    linarith only [h0,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h1)]
  change 2/15 ≤ t*s.m
  by_contra! hn
  have h3 := pow_le_pow_left₀ (add_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (mul_nonneg ht s.hm))
    (add_le_add_right hn.le (1/4:ℝ)) 2
  linarith only [h2,h3]

lemma U_product (hs : s.Large) : 4*s.U*s.rev.U ≤ 121/225 := by
  have h0 := s.U_sum
  have h1 := s.cost_large hs
  have h2 : s.U+s.rev.U ≤ 11/15 := by linarith
  nlinarith only [sq_nonneg (s.U-s.rev.U),
    pow_le_pow_left₀ (add_nonneg s.U_nn s.rev.U_nn) h2 2]

lemma op_product : 4*s.op*s.rev.op ≤ 1 := by
  have he : s.op+s.rev.op ≤ 1 := (add_le_add s.op_le s.rev.op_le).trans_eq s.mean_sum
  nlinarith only [sq_nonneg (s.op-s.rev.op),pow_le_pow_left₀ (add_nonneg s.op_nn s.rev.op_nn) he 2]

lemma U_dominant_low (hs : s.Large) (hb : 5/6 ≤ s.m) (hl : s.p ≤ 1/2) :
    4*s.U*s.rev.U ≤ 4/9 := by
  have h0 := (s.large_open hs).1
  have h1 := sub_pos.mpr (s.large_open hs).2
  rcases le_total s.p (3/10) with h|h
  · have hp : 9/50 ≤ s.p := by
      by_contra! hh
      linarith only [s.large_p hs,
        mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ 1-9/50-s.p by linarith)]
    let u := 1/6 + 5/6*s.p^2
    let v := 5/6*(1-s.p)^2
    have hu : s.U ≤ u := by
      unfold U u
      linarith only [s.sum,s.hc,mul_nonneg (sub_nonneg.mpr hb)
        (sub_nonneg.mpr (show s.p^2 ≤ 1 from pow_le_one₀ h0.le s.hp.2))]
    have hv : u ≤ v := by unfold u v;linarith only [h]
    have hsum : s.U+s.rev.U ≤ u+v := by
      rw [s.U_sum]
      unfold cost u v
      linarith only [mul_le_mul_of_nonneg_left hb (mul_pos h0 h1).le]
    have hprod : u*v ≤ 1/9 := endpoint_low hp h
    linarith only [hprod, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hu.trans hv)),
      mul_le_mul_of_nonneg_left hsum s.U_nn]
  · have hp : 21/100 ≤ s.p*(1-s.p) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 7/10-s.p by linarith)]
    have hc : 1/6 ≤ s.cost := by
      unfold cost
      linarith only [mul_le_mul hp hb (by norm_num) (mul_pos h0 h1).le]
    have hsum : s.U+s.rev.U ≤ 2/3 := by rw [s.U_sum];linarith
    nlinarith only [sq_nonneg (s.U-s.rev.U),
      pow_le_pow_left₀ (add_nonneg s.U_nn s.rev.U_nn) hsum 2]

lemma U_dominant (hs : s.Large) (hb : 5/6 ≤ s.m) : 4*s.U*s.rev.U ≤ 4/9 := by
  rcases le_total s.p (1/2) with h|h
  · exact s.U_dominant_low hs hb h
  have h' := s.rev.U_dominant_low (s.large_rev hs) hb (by change 1-s.p ≤ 1/2; linarith)
  rw [s.invol] at h'
  linarith only [h']

lemma mean_small (hs : s.Large) (hh : 4/9 < 4*s.U*s.rev.U) : s.mean ≤ 2/3 := by
  have hz : s.U+s.rev.U ≤ 11/15 := by rw [s.U_sum];linarith only [s.cost_large hs]
  have h0 : (s.U-s.rev.U)^2 < 1/9 := by
    nlinarith only [hh,pow_le_pow_left₀ (add_nonneg s.U_nn s.rev.U_nn) hz 2]
  rw [s.U_diff] at h0
  by_contra! hn
  nlinarith only [h0,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3)
    (show (1:ℝ)/3 ≤ 2*s.mean-1 by linarith only [hn]) 2]

lemma op_small (hs : s.Large) (hh : 4/9 < 4*s.U*s.rev.U) :
    s.op ≤ s.mean - s.a/5 := by
  have h := s.mean_small hs hh
  have h0 := s.cost_large hs
  have h1 : 0 < s.mean := by linarith only [h0,s.U_sub,s.U_nn]
  unfold op
  apply sub_le_sub_left
  rw [le_div_iff₀ h1]
  linarith only [mul_le_mul_of_nonneg_right h s.ha,mul_le_mul_of_nonneg_right h0 s.ha]

theorem end_bounds (hs : s.Large) :
    ∃ k : Bool, 4*s.U*s.rev.U ≤ G k ∧ 4*s.op*s.rev.op ≤ L k := by
  rcases le_or_gt (4*s.U*s.rev.U) (4/9) with h|h
  · exact ⟨true,h,s.op_product⟩
  refine ⟨false,s.U_product hs,?_⟩
  have hx := s.op_small hs h
  have hy := s.rev.op_small (s.large_rev hs) (by rw [s.invol];linarith only [h])
  have hb := not_le.mp (fun hl => not_lt.mpr (s.U_dominant hs hl) h)
  change s.rev.op ≤ s.rev.mean - s.c/5 at hy
  have h1 : s.op + s.rev.op ≤ 29/30 := by
    linarith only [hx,hy,s.mean_sum,s.sum,hb]
  change 4*s.op*s.rev.op ≤ 841/900
  nlinarith only [pow_le_pow_left₀ (add_nonneg s.op_nn s.rev.op_nn) h1 2,
    sq_nonneg (s.op-s.rev.op)]

end Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
