import ForkFace
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open Wedge
noncomputable section

namespace Fork
lemma convex_quad {L R a b c x t : ℝ}
    (ha : 0 ≤ a) (hl : L ≤ x) (hr : x ≤ R)
    (h1 : a*L^2+b*L+c ≤ t) (h2 : a*R^2+b*R+c ≤ t) :
    a*x^2+b*x+c ≤ t := by
  rcases (hl.trans hr).eq_or_lt with he|he
  · rw [show x=L by linarith];exact h1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hl),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hl))
      (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr he.le))]

def shape (h k d U V g a b x : ℝ) :=
  g*(1+(x^2*h+x*d)/U-(a-b*x)*((x*k-d)/V))

lemma shape_bound {h k d U V g a b L R x : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hg : 0 ≤ g) (hb : 0 ≤ b) (hl : L ≤ x) (hr : x ≤ R)
    (h1 : shape h k d U V g a b L ≤ 1) (h2 : shape h k d U V g a b R ≤ 1) :
    shape h k d U V g a b x ≤ 1 := by
  have he (y : ℝ) : shape h k d U V g a b y =
      g*(h/U+b*k/V)*y^2+g*(d/U-(a*k+b*d)/V)*y+g*(1+a*d/V) := by
    unfold shape
    ring
  rw [he] at h1 h2 ⊢
  exact convex_quad (by positivity) hl hr h1 h2

end Fork

namespace Wedge.Signal
open Fork
variable (s : Signal)

lemma bound_pts (hs : s.Active) :
    (∃ r : Signal, r.mean=s.mean ∧ r.cost=s.cost ∧ s.p ≤ r.p ∧ r.a=0) := by
  have hg := s.interaction.2
  have h1 := s.u_pos hs
  have h2 := (s.active_mean hs).2.1
  have h3 : s.mean^2 ≤ s.U := by
    rw [s.U_sub]
    linarith only [hg,congrArg (fun x => x*s.mean) s.mean_sum]
  let p := s.U/s.mean
  let m := s.mean^2/s.U
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg h1.le h2.le,(div_le_one h2).mpr (s.U_sub.le.trans (sub_le_self _ s.cost_nn))⟩
  have hm : m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) h1.le,(div_le_one h1).mpr h3⟩
  let r : Signal := ⟨p,0,m,1-m,hp,le_rfl,hm.1,sub_nonneg.mpr hm.2,by ring⟩
  refine ⟨r,?_,?_,?_,rfl⟩
  · change 0+p*m=s.mean
    unfold p m
    field_simp
    ring
  · change p*(1-p)*m=s.cost
    unfold p m
    field_simp
    linarith only [s.U_sub]
  · change s.p ≤ s.U/s.mean
    rw [le_div_iff₀ h2]
    unfold U mean
    linarith only [mul_nonneg (sub_nonneg.mpr s.hp.2) s.ha]

lemma shape_eq (a b : ℝ) :
    shape s.mean s.rev.mean s.cost s.U s.rev.U s.width a b s.p =
    s.width*(1+s.take-(a-b*s.p)*s.cut) := by
  have he : s.p^2*s.mean+s.p*s.cost=s.same := by
    unfold mean cost same
    linarith only [congrArg (fun x => x*s.p^2) s.sum]
  have hf : s.p*s.rev.mean-s.cost=s.p*s.c := by
    simp only [mean,cost,rev]
    ring
  rw [shape,he,hf];rfl

lemma active_face {a b : ℝ} (h : s.Active) (hp : s.a=0 ∨ s.c=0)
    (ha : Fork.slope s.p ≤ a-b*s.p) :
    shape s.mean s.rev.mean s.cost s.U s.rev.U s.width a b s.p ≤ 1 := by
  rw [s.shape_eq]
  have he : s.width*(1+s.take-Fork.slope s.p*s.cut) ≤ 1 := by
    rcases hp with hp|hp
    · exact s.face_simple h hp
    · exact s.face_dual h hp
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ha s.cut_nn) _) s.width_nn) he

lemma support_line (h : s.Active) {a b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ x, Fork.slope x ≤ a-b*x) : s.width*(1+s.take-(a-b*s.p)*s.cut) ≤ 1 := by
  obtain ⟨r,hr,hd,hp,hr'⟩ := s.bound_pts h
  obtain ⟨u,hu,hc,hq,hu'⟩ := s.rev.bound_pts (s.active_rev h)
  have l1 : u.rev.mean=s.mean := by
    linarith only [hu,u.mean_sum,s.mean_sum]
  have l2 : u.rev.cost=s.cost := by rw [u.cost_same,hc,s.cost_same]
  have l3 : u.rev.p ≤ s.p := by
    change 1-s.p ≤ u.p at hq
    change 1-u.p ≤ s.p
    linarith
  have bound (v : Signal) (h1 : v.mean=s.mean) (h2 : v.cost=s.cost)
      (hf : v.a=0 ∨ v.c=0) : shape s.mean s.rev.mean s.cost s.U s.rev.U s.width a b v.p ≤ 1 := by
    have h0 : v.Active := by unfold Active;rw [h2];exact h
    have hk : v.rev.mean=s.rev.mean := by linarith only [v.mean_sum,s.mean_sum,h1]
    have hv : v.U=s.U := by rw [v.U_sub,s.U_sub,h1,h2]
    have hv' : v.rev.U=s.rev.U := by rw [v.rev.U_sub,s.rev.U_sub,v.cost_same,s.cost_same,hk,h2]
    have hg : v.width=s.width := by rw [width,width,hv,hv']
    have hh := v.active_face h0 hf (ha v.p)
    rwa [h1,hk,h2,hv,hv',hg] at hh
  rw [←s.shape_eq]
  exact shape_bound s.mean_nn s.rev.mean_nn s.U_nn s.rev.U_nn s.width_nn hb l3 hp
    (bound u.rev l1 l2 (.inr hu')) (bound r hr hd (.inl hr'))

lemma width_cut (h : s.Active) :
    s.width*(1+s.take-Fork.slope s.p*s.cut) ≤ 1 := by
  unfold Fork.slope
  rcases min_choice (l₁ s.p) (min (l₂ s.p) (l₃ s.p)) with he|he
  · rw [he]
    exact s.support_line h (a:=29/25) (b:=7/40) (by norm_num) (fun _ => min_le_left _ _)
  rw [he]
  rcases min_choice (l₂ s.p) (l₃ s.p) with he'|he'
  · rw [he']
    have hh (x : ℝ) : Fork.slope x ≤ 111/80 - 1/2*x := by
      rw [show 111/80-1/2*x=l₂ x by unfold l₂;ring]
      exact min_le_of_right_le (min_le_left _ _)
    have hu := s.support_line h (by norm_num) hh
    rw [show 111/80-1/2*s.p=l₂ s.p by unfold l₂;ring] at hu
    exact hu
  · rw [he']
    exact s.support_line h (a:=63/40) (b:=3/4) (by norm_num)
      (fun _ => min_le_of_right_le (min_le_right _ _))

lemma width_copy (h : s.Active) : s.width*(s.take+s.rev.take) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.width_nn) (s.width_cut h)
  rw [s.rev.take_eq (s.active_rev h),s.invol]
  have hh : 1+s.rev.p=2-s.p := by simp only [rev];ring
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_right (slope_bound s.hp.2) s.cut_nn]

end Wedge.Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
