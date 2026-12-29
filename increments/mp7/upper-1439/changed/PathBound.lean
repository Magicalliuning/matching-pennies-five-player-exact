import PathPoly

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
namespace Wedge.Signal
variable (s j : Signal)

def Active := 1/8 ≤ s.cost
lemma active_rev (h : s.Active) : s.rev.Active := by unfold Active; rwa [s.cost_same]
lemma active_pos (h : s.Active) : 0 < s.cost := lt_of_lt_of_le (by norm_num) h
lemma active_open (h : s.Active) : s.p ∈ Set.Ioo (0:ℝ) 1 := (s.live_cost (s.active_pos h)).1
lemma active_w (h : s.Active) : 1/8 ≤ s.p*(1-s.p)*(1-s.c) :=
  le_trans h (mul_le_mul_of_nonneg_left (by linarith only [s.sum,s.ha] : s.m ≤ 1-s.c)
    (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)))
lemma active_w_pos (h : s.Active) : 0 < 1-s.c :=
  by linarith only [s.sum,s.ha,(s.live_cost (s.active_pos h)).2]
lemma active_mean (h : s.Active) : 0 < s.U ∧ 0 < s.mean ∧ 0 < s.op :=
  s.umean_cost (s.active_pos h)
lemma active_g (h : s.Active) : s.g2 ≤ 9/16 :=
  (s.g_cost (show 1/8 ≤ s.cost from h)).trans (by norm_num)
lemma active_m (h : s.Active) : 1/2 ≤ s.m := by
  unfold Active cost at h
  linarith only [h,mul_nonneg s.hm (sq_nonneg (2*s.p-1))]
lemma active_op (h : s.Active) : s.mean*s.op=s.mean^2-s.cost*s.a := by
  unfold op
  rw [mul_sub,mul_div_cancel₀ _ (s.active_mean h).2.1.ne']
  ring

lemma active_l (h : s.Active) :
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
    have hx := s.active_op h
    have hy := s.rev.active_op (s.active_rev h)
    rw [s.cost_same] at hy
    change s.rev.mean*s.rev.op = s.rev.mean^2 - s.cost*s.c at hy
    unfold z T l2
    linarith only [congrArg₂ (fun a b : ℝ => a*b) hx hy,
      congrArg (fun y : ℝ => y*s.cost) s.interaction.1]
  have hl : s.l2 ≤ 4*z-16*s.cost*T := by
    have hp : 0 < z := mul_pos (s.active_mean h).2.1 (s.rev.active_mean (s.active_rev h)).2.1
    apply le_of_mul_le_mul_left _ hp
    have hz0 : 0 ≤ 1-4*z := by linarith only [hz,sq_nonneg (2*s.mean-1)]
    linarith only [he,mul_nonneg (mul_nonneg h0 ht) hz0]
  unfold T at hl
  linarith only [hl,hz,congrArg (fun u : ℝ => u*s.cost*s.m) hz]

lemma active_hull (h : s.Active) : s.g2 + 5/2*s.l2 ≤ 11/4 := by
  have h1 : 1/4 ≤ 4*s.cost*s.m := by
    linarith only [mul_le_mul (show 1/8 ≤ s.cost from h) (s.active_m h) (by norm_num) s.cost_nn]
  have h2 : 0 ≤ 1-4*s.cost := by linarith only [s.cost_low]
  have h3 : 0 ≤ 1-4*s.cost*s.m := by
    linarith only [mul_le_of_le_one_right s.cost_nn s.wm,s.cost_low]
  have h4 : 0 ≤ s.cost*(1-s.cost)*(s.a*s.c) :=
    mul_nonneg (mul_nonneg s.cost_nn (by linarith only [s.cost_low])) (mul_nonneg s.ha s.hc)
  have h5 := s.g_cost (le_refl s.cost)
  have hh : 1/8 ≤ s.cost := h
  linarith only [h5,s.active_l h,mul_nonneg h2 (sub_nonneg.mpr h1),
    mul_nonneg h2 (sub_nonneg.mpr hh),mul_nonneg h3 (sq_nonneg (2*s.mean-1)),h4]

lemma active_yes (hs : s.Active) (hj : j.Active) : 0 < s.yes j :=
  mul_pos (pow_pos (j.active_open hj).1 _) (lt_min (s.active_mean hs).1
    (mul_pos (s.active_mean hs).2.2 (j.active_w_pos hj)))

lemma active_skip (hs : s.Active) (hj : j.Active) : 0 < s.skip j :=
  mul_pos (s.active_mean hs).2.2 (j.active_mean hj).1

lemma active_edge (hs : s.Active) (hj : j.Active) {m : ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) :
    64*(m*s.yes j)*(m*s.rev.yes j.rev+(1-m)*s.rev.skip j.rev) ≤ 601/1000 := by
  have h1 : 64*s.yes j*s.rev.yes j.rev ≤ 16*s.g2*j.p^2*(1-j.p)^2 := by
    have he : s.yes j ≤ j.p^2*s.U := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    have he' : s.rev.yes j.rev ≤ (1-j.p)^2*s.rev.U :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    have h := mul_le_mul he he' (s.rev.active_yes j.rev (s.active_rev hs) (j.active_rev hj)).le
      (mul_nonneg (sq_nonneg _) s.U_nn)
    unfold g2
    linarith only [h]
  have h2 : 64*s.yes j*s.rev.skip j.rev ≤ 16*s.l2*j.p^2*(1-j.p*(2-j.p)*(1-j.c))*(1-j.c) := by
    have ht : s.yes j ≤ j.p^2*(s.op*(1-j.c)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    have hb := mul_le_mul ht j.rev_limit j.rev.U_nn
      (mul_nonneg (sq_nonneg _) (mul_nonneg s.op_nn (j.active_w_pos hj).le))
    unfold l2 skip
    linarith only [mul_le_mul_of_nonneg_right hb s.rev.op_nn]
  let A := 16*j.p^2*(1-j.p)^2*m^2
  let B := 16*j.p^2*(1-j.p*(2-j.p)*(1-j.c))*(1-j.c)*m*(1-m)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by
    have h0 := j.rev.U_nn.trans j.rev_limit
    have hu := j.active_w_pos hj
    have hq := hm.1
    have ht := sub_nonneg.mpr hm.2
    unfold B
    positivity
  have h3 := Narrow.mix_hull ha hb (s.active_g hs) s.op_product (s.active_hull hs)
    (fun k => by
      unfold A B
      linarith only [Narrow.mix_edge k (j.active_open hj) (j.active_w hj) hm])
  unfold A B at h3
  unfold l2 at h2
  linarith only [h3,mul_le_mul_of_nonneg_right h1 (sq_nonneg m),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]

theorem active_path (hs : s.Active) (hj : j.Active) (k : Signal) :
    64*(k.m*s.yes j+k.a*s.skip j)*(k.m*s.rev.yes j.rev+k.c*s.rev.skip j.rev) ≤ 601/1000 := by
  apply mix_both (s.active_yes j hs hj) (s.rev.active_yes j.rev (s.active_rev hs) (j.active_rev hj))
    (s.active_skip j hs hj) (s.rev.active_skip j.rev (s.active_rev hs) (j.active_rev hj))
    k.hm k.ha k.hc (by linarith only [k.sum])
  · have he := mul_le_mul s.op_product (j.active_g hj)
      (show 0 ≤ j.g2 from mul_nonneg (mul_nonneg (by norm_num) j.U_nn) j.rev.U_nn)
      zero_le_one
    unfold g2 at he
    unfold skip
    linarith only [he]
  · exact fun m hm => s.active_edge j hs hj hm
  · intro m hm
    have he := s.rev.active_edge j.rev (s.active_rev hs) (j.active_rev hj) hm
    rwa [s.invol,j.invol] at he

end Wedge.Signal

variable {p : Bias} {t : Tab} {i j : Player}

theorem Triangle.active_wedge (r : Triangle) (ht : Admissible t) (p : Bias)
    (hs : (sig p ht r.i r.e true).Active) (hj : (sig p ht r.j r.f true).Active) :
    64 * lossSq t p r.team ≤ 601/1000 := by
  have hp := r.row_limit ht p true (Signal.active_mean _ hs).2.1
  have hs' : (sig p ht r.i r.e (!true)).Active := by
    rw [sig_rev]
    exact Signal.active_rev _ hs
  have hq := r.row_limit ht p (!true) (Signal.active_mean _ hs').2.1
  rw [sig_rev,sig_rev,sig_rev] at hq
  change colSq t p r.team false ≤ _ at hq
  have h := mul_le_mul hp hq (ms_nn _ _) ((ms_nn _ _).trans hp)
  unfold lossSq
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64)).trans
  rw [← mul_assoc]
  exact Signal.active_path _ _ hs hj (sig p ht r.k r.f true)

theorem path_break {r : Triangle} (ht : Admissible t) (h : Breaks t p r)
    (hj : Lead p t r.j r.k) : False := by
  have h1 := h.1.2
  have h2 := hj.2
  rw [as_cost p ht] at h1 h2
  exact h.2.2.not_ge (r.active_wedge ht p h1.le h2.le)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
