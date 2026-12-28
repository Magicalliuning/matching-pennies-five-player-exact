import ForkPoly

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open Wedge
noncomputable section
namespace Fork

lemma certify {p m : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (1/2:ℝ) 1)
    (ht : 1/8 ≤ p*(1-p)*m) : 0 ≤ cert p m (slope p) := by
  have h1 := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have h2 := ht.trans (mul_le_of_le_one_right h1 hm.2)
  have hu : p < 43/50 := by
    by_contra! hv
    linarith only [h2,mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ p+43/50-1 by linarith)]
  rcases hm.2.eq_or_lt with he|he
  · rw [he]
    have h3 : p*(1-p) ≤ 1/4 := by linarith only [sq_nonneg (2*p-1)]
    have h4 : 0 ≤ 1-16*(p*(1-p))^2 := by linarith only [pow_le_pow_left₀ h1 h3 2]
    unfold cert V
    linarith only [mul_nonneg (sq_nonneg (1-p)) h4]
  rcases lt_or_ge p (7/10) with h|h
  · rw [slope_left h.le]
    rcases lt_or_ge p (1/2) with h0|h0
    · exact piece0 hp.1 h0 hm.1 he
    rcases lt_or_ge m (5/8) with h3|h3
    · exact piece1 h0 h hm.1 h3
    rcases lt_or_ge m (3/4) with h4|h4
    · exact piece2 h0 h h3 h4
    rcases lt_or_ge p (3/5) with h5|h5
    · rcases lt_or_ge m (7/8) with h6|h6
      · exact piece3 h0 h5 h4 h6
      · exact piece4 h0 h5 h6 he
    exact piece5 h5 h h4 he
  have h3 : line p ≤ m := le_of_mul_le_mul_left ((line_cap h).trans ht)
    (lt_of_lt_of_le (by norm_num) h2)
  let x := (m-line p)/(1-line p)
  have h4 : 0 < 1-line p := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h3) h4.le
  have hy : x < 1 := (div_lt_one h4).mpr (by linarith)
  have hx' : m=line p+(1-line p)*x := by
    unfold x
    rw [mul_div_cancel₀ _ h4.ne']
    ring
  rw [hx']
  rcases lt_or_ge p (3/4) with h5|h5
  · rw [slope_middle h h5.le]
    rcases lt_or_ge x (1/4) with h6|h6
    · exact piece6 h h5 hx h6
    rcases lt_or_ge x (1/2) with h7|h7
    · exact piece7 h h5 h6 h7
    exact piece8 h h5 h7 hy
  · rw [slope_right h5]
    exact piece9 h5 hu hx hy

end Fork

namespace Wedge.Signal
open Fork
variable (s : Signal)

def width := 2*Real.sqrt (s.U*s.rev.U)
def take := s.same/s.U
def cut := s.p*s.c/s.rev.U

lemma width_nn : 0 ≤ s.width := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
lemma width_sq : s.width^2 = s.g2 := by
  unfold width g2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg s.U_nn s.rev.U_nn)]
  ring
lemma width_rev : s.rev.width=s.width := by rw [width,width,s.invol,mul_comm s.rev.U]
lemma width_bound (h : s.Active) : s.width ≤ 3/4 :=
  le_of_sq_le_sq (by rw [s.width_sq]; linarith only [s.active_g h]) (by norm_num)

lemma cut_nn : 0 ≤ s.cut := div_nonneg (mul_nonneg s.hp.1 s.hc) s.rev.U_nn
lemma take_nn : 0 ≤ s.take := div_nonneg s.same_nn s.U_nn
lemma u_pos (h : s.Active) : 0 < s.U := (s.active_mean h).1
lemma take_eq (h : s.Active) : s.take=1-(1+s.p)*s.rev.cut := by
  simp only [take,cut,rev,sub_sub_cancel]
  have h0 := s.u_pos h
  change s.same/s.U=1-(1+s.p)*((1-s.p)*s.a/s.U)
  field_simp
  unfold same U
  linarith only [congrArg (fun x : ℝ => s.p^2*x) s.sum]

lemma take_le (h : s.Active) : s.take ≤ 1 := by
  rw [s.take_eq h]
  exact sub_le_self _ (mul_nonneg (add_nonneg zero_le_one s.hp.1) s.rev.cut_nn)

lemma face_cost (h : s.Active) (h0 : s.a=0) :
    s.width * (2-Fork.slope s.p*s.cut) ≤ 1 := by
  have hc : s.c = 1-s.m := by linarith only [s.sum,h0]
  have he : s.rev.U = V s.p s.m := by
    simp only [V,U,rev,hc]
    ring
  have hh := certify s.hp ⟨s.active_m h,s.wm⟩ h
  have hp := s.rev.u_pos (s.active_rev h)
  have hu : s.U=s.p^2*s.m := by simp [U,h0]
  unfold cut
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',one_mul]
  apply le_of_sq_le_sq _ hp.le
  rw [mul_pow,s.width_sq,g2,hu,hc]
  unfold cert at hh
  rw [←he] at hh
  linarith only [mul_nonneg hp.le hh]

lemma face_simple (h : s.Active) (h0 : s.a=0) :
    s.width*(1+s.take-Fork.slope s.p*s.cut) ≤ 1 := by
  have h1 : s.rev.cut=0 := by simp [cut,rev,h0]
  rw [s.take_eq h,h1,mul_zero,sub_zero,one_add_one_eq_two]
  exact s.face_cost h h0

lemma face_dual (h : s.Active) (h0 : s.c=0) :
    s.width*(1+s.take-Fork.slope s.p*s.cut) ≤ 1 := by
  have h1 := s.rev.face_cost (s.active_rev h) h0
  rw [s.width_rev] at h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.width_nn) h1
  rw [s.take_eq h]
  have h2 : Fork.slope s.rev.p ≤ 1+s.p := by
    have h3 := slope_bound s.rev.hp.2
    change Fork.slope s.rev.p ≤ 2-(1-s.p) at h3
    linarith
  linarith only [mul_le_mul_of_nonneg_right h2 s.rev.cut_nn,
    mul_nonneg (slope_nn s.hp.2) s.cut_nn]

end Wedge.Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
