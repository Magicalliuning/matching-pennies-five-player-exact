import WedgeEnd
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
noncomputable section

/-- Domination by one edge of the triangle of possible last responses. -/
lemma mix_one {A B C D m t u R : ℝ}
    (hA : 0 < A) (_hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hs : m+t+u=1)
    (hdet : C*D ≤ A*D+B*C) (hord : t*C*B ≤ u*D*A)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, 64*(y*A)*(y*B+(1-y)*D) ≤ R) :
    64*(m*A+t*C)*(m*B+u*D) ≤ R := by
  let y := (m*A+t*C)/A
  have hy : 0 ≤ y := by unfold y; positivity
  have he : y*A = m*A+t*C := div_mul_cancel₀ _ hA.ne'
  have hy1 : y ≤ 1 := by
    apply le_of_mul_le_mul_right _ (mul_pos hA hD)
    linarith only [congrArg (fun z : ℝ => z*D) he,hord,mul_le_mul_of_nonneg_left hdet ht,
      congrArg (fun z : ℝ => z*A*D) hs]
  have hq : m*B+u*D ≤ y*B+(1-y)*D := by
    apply le_of_mul_le_mul_right _ hA
    linarith only [congrArg (fun z : ℝ => z*(B-D)) he,mul_le_mul_of_nonneg_left hdet ht,
      congrArg (fun z : ℝ => z*A*D) hs]
  rw [← he]
  exact le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) (h y ⟨hy,hy1⟩)

lemma mix_both {A B C D m t u R : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : m+t+u=1)
    (h0 : 16*C*D ≤ R)
    (h1 : ∀ y ∈ Set.Icc (0:ℝ) 1, 64*(y*A)*(y*B+(1-y)*D) ≤ R)
    (h2 : ∀ y ∈ Set.Icc (0:ℝ) 1, 64*(y*B)*(y*A+(1-y)*C) ≤ R) :
    64*(m*A+t*C)*(m*B+u*D) ≤ R := by
  rcases le_total (A*D+B*C) (C*D) with h|h
  · have h3 : D*(m*A+t*C)+C*(m*B+u*D) ≤ C*D := by
      linarith only [mul_le_mul_of_nonneg_left h hm,congrArg (fun z : ℝ => z*C*D) hs]
    have h4 : 4*(m*A+t*C)*(m*B+u*D) ≤ C*D := by
      apply le_of_mul_le_mul_right _ (mul_pos hC hD)
      linarith only [pow_le_pow_left₀ (by positivity) h3 2,
        sq_nonneg (D*(m*A+t*C)-C*(m*B+u*D))]
    linarith only [h4,h0]
  rcases le_total (t*C*B) (u*D*A) with ho|ho
  · exact mix_one hA hB hC hD hm ht hs h ho h1
  · have he := mix_one hB hA hD hC hm hu (show m+u+t=1 by linarith)
      (by linarith only [h]) ho h2
    linarith only [he]

namespace Signal
variable (s j : Signal)

lemma U_pos (hs : s.Large) : 0 < s.U := by
  have hp := s.large_open hs
  have h1 : 0 < s.m := by
    refine s.hm.lt_of_ne fun he => ?_
    have h0 := s.cost_large hs
    unfold cost at h0
    rw [← he,mul_zero] at h0
    norm_num at h0
  exact add_pos_of_nonneg_of_pos s.ha (mul_pos (pow_pos hp.1 _) h1)

lemma op_pos (hs : s.Large) : 0 < s.op := by
  apply lt_of_lt_of_le (s.U_pos hs)
  rw [s.U_sub,op]
  have h0 : 0 < s.mean := by linarith only [s.cost_large hs,s.U_sub,s.U_nn]
  have hh : s.a ≤ s.mean := le_add_of_nonneg_right (mul_nonneg s.hp.1 s.hm)
  apply sub_le_sub_left
  rw [div_le_iff₀ h0]
  exact mul_le_mul_of_nonneg_left hh s.cost_nn

lemma w_pos (hs : s.Large) : 0 < 1-s.c := by
  have h0 : 0 < s.p*(1-s.p)*(1-s.c) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<4/27) (s.large_w hs)
  exact pos_of_mul_pos_right h0 (mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2))

lemma rev_limit : s.rev.U ≤ 1-s.p*(2-s.p)*(1-s.c) := by
  change s.c + (1-s.p)^2*s.m ≤ _
  linarith only [congrArg (fun z : ℝ => z*(1-s.p)^2) s.sum,
    mul_nonneg (sq_nonneg (1-s.p)) s.ha]

def yes : ℝ := j.p^2 * min s.U (s.op*(1-j.c))
def skip : ℝ := s.op*j.U

lemma yes_pos (hs : s.Large) (hj : j.Large) : 0 < s.yes j :=
  mul_pos (pow_pos (j.large_open hj).1 _) (lt_min (s.U_pos hs)
    (mul_pos (s.op_pos hs) (j.w_pos hj)))

lemma skip_pos (hs : s.Large) (hj : j.Large) : 0 < s.skip j :=
  mul_pos (s.op_pos hs) (j.U_pos hj)

lemma both_yes (hs : s.Large) (hj : j.Large) :
    64*s.yes j*s.rev.yes j.rev ≤ 64*(j.p^2*s.U)*((1-j.p)^2*s.rev.U) := by
  have he : s.yes j ≤ j.p^2*s.U := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have he' : s.rev.yes j.rev ≤ (1-j.p)^2*s.rev.U :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) he'
    (s.rev.yes_pos j.rev (s.large_rev hs) (j.large_rev hj)).le
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) s.U_nn))

lemma one_yes (hs : s.Large) (hj : j.Large) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) :
    64*(m*s.yes j)*(m*s.rev.yes j.rev + (1-m)*s.rev.skip j.rev) ≤ 16/27 := by
  obtain ⟨k,hg,hl⟩ := s.end_bounds hs
  have hA : 64*s.yes j*s.rev.yes j.rev ≤ 16*G k*j.p^2*(1-j.p)^2 := by
    refine (s.both_yes j hs hj).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg j.p) (sq_nonneg (1-j.p)))]
  have hB : 64*s.yes j*s.rev.skip j.rev ≤
      16*L k*j.p^2*(1-j.p*(2-j.p)*(1-j.c))*(1-j.c) := by
    have ht : s.yes j ≤ j.p^2*(s.op*(1-j.c)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    have hb := mul_le_mul ht j.rev_limit j.rev.U_nn
      (mul_nonneg (sq_nonneg _) (mul_nonneg s.op_nn (j.w_pos hj).le))
    have hr := mul_le_mul_of_nonneg_right hb s.rev.op_nn
    have he := mul_le_mul_of_nonneg_right hl
      (mul_nonneg (mul_nonneg (sq_nonneg j.p) (j.rev.U_nn.trans j.rev_limit)) (j.w_pos hj).le)
    unfold skip
    linarith only [hr,he]
  have h0 := mix_product k (j.large_open hj) (j.large_w hj) hm
  linarith only [h0,mul_le_mul_of_nonneg_right hA (sq_nonneg m),
    mul_le_mul_of_nonneg_right hB (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]

theorem path_num (hs : s.Large) (hj : j.Large) (k : Signal) :
    64*(k.m*s.yes j+k.a*s.skip j)*(k.m*s.rev.yes j.rev+k.c*s.rev.skip j.rev) ≤ 16/27 := by
  apply mix_both (s.yes_pos j hs hj) (s.rev.yes_pos j.rev (s.large_rev hs) (j.large_rev hj))
    (s.skip_pos j hs hj) (s.rev.skip_pos j.rev (s.large_rev hs) (j.large_rev hj))
    k.hm k.ha k.hc (by linarith only [k.sum])
  · have he := mul_le_mul s.op_product (j.U_product hj)
      (show 0 ≤ 4*j.U*j.rev.U from mul_nonneg (mul_nonneg (by norm_num) j.U_nn) j.rev.U_nn)
      zero_le_one
    unfold skip
    linarith only [he]
  · exact fun m hm => s.one_yes j hs hj hm
  · intro m hm
    have he := s.rev.one_yes j.rev (s.large_rev hs) (j.large_rev hj) hm
    rwa [s.invol,j.invol] at he

end Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wedge
