import PairPoly

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
namespace Wedge.Signal
open Four
variable (s j : Signal)

def level := s.p*(1-s.p)*((1-s.a)*(1-s.c))
def same := s.p^2*(1-s.c)
def mass2 := j.m*s.same + j.a*s.U
def joined := 16*s.mass2 j*s.rev.mass2 j.rev

lemma level_rev : s.rev.level = s.level := by simp [level,rev];ring
lemma same_nn : 0 ≤ s.same := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr s.wc)
lemma same_pos (h : s.Direction) : 0 < s.same :=
  mul_pos (pow_pos (s.open_dir h).1 _) (s.w_dir_pos h)
lemma mass2_nn : 0 ≤ s.mass2 j :=
  add_nonneg (mul_nonneg j.hm s.same_nn) (mul_nonneg j.ha s.U_nn)
lemma mass2_form :
    s.mass2 j = s.p^2 * ((1-s.c)*(1-j.c)) + (1-s.p^2)*(s.a*j.a) := by
  unfold mass2 same U
  linarith only [congrArg (fun z : ℝ => z * s.p^2 * j.a) s.sum,
    congrArg (fun z : ℝ => z * s.p^2 * (1-s.c)) j.sum]

lemma mass2_comm (hp : s.p=j.p) : s.mass2 j = j.mass2 s := by
  rw [mass2_form,mass2_form,hp]
  ring

lemma joined_comm (hp : s.p=j.p) : s.joined j = j.joined s := by
  unfold joined
  rw [s.mass2_comm j hp,s.rev.mass2_comm j.rev (by simp [rev,hp])]

lemma pair_band_edge (h : s.level ∈ Set.Icc lo hi) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) :
    64*(m*s.same)*(m*s.rev.same+(1-m)*s.rev.U) ≤ 4*target := by
  have hs : s.Direction := h.1
  have hp := s.open_dir hs
  let p := s.p
  let q := 1-p
  let y := (1-s.a)*(1-s.c)
  have h0 : 0 < p := hp.1
  have h1 : 0 < q := sub_pos.mpr hp.2
  have ht : p*q ≤ 1/4 := by unfold q;nlinarith only [sq_nonneg (2*p-1)]
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr s.wa) (sub_nonneg.mpr s.wc)
  have h2 : 9/64 ≤ p*q*y := h.1
  have h3 : 1/2 ≤ y := by linarith only [h2,mul_le_mul_of_nonneg_right ht hy]
  have h4 : y ≤ 1-s.c := mul_le_of_le_one_left (sub_nonneg.mpr s.wc) (sub_le_self _ s.ha)
  have h5 : (1-s.c)*s.c ≤ y*(1-y) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ y+(1-s.c)-1 by linarith)]
  have ha : s.same*s.rev.same = p*q*s.level := by
    unfold same level p q
    simp only [rev]
    ring
  have hb : s.same*(s.rev.U-s.rev.same)*q^2 ≤ p*(2-p)*s.level*(p*q-s.level) := by
    have h6 : 0 < 2-p := by unfold p;linarith [hp.2]
    have he : s.rev.U-s.rev.same = p*(2-p)*s.c := by
      simp only [U,same,rev,p]
      linarith only [congrArg (fun u : ℝ => u*(1-s.p)^2) s.sum]
    rw [he]
    change p^2*(1-s.c)*(p*(2-p)*s.c)*q^2 ≤ p*(2-p)*(p*q*y)*(p*q-p*q*y)
    linarith only [mul_le_mul_of_nonneg_left h5 (show 0 ≤ p^3*(2-p)*q^2 by positivity)]
  have hu := side_bound hp h hm
  change 16*p*q*s.level*m*q^2 + 16*p*(2-p)*s.level*(p*q-s.level)*m*(1-m) ≤ target*q^2 at hu
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h1)
  linarith only [hu,congrArg (fun u : ℝ => u*m*q^2) ha,
    mul_le_mul_of_nonneg_right hb (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]

theorem pair_band (h : s.level ∈ Set.Icc lo hi) : s.joined j ≤ target := by
  have hs : s.Direction := h.1
  have hv : s.rev.level ∈ Set.Icc lo hi := s.level_rev.symm ▸ h
  have hz :=
    mix_both (s.same_pos hs) (s.rev.same_pos (s.direction_rev hs))
      (s.dir_umean hs).1 (s.rev.dir_umean (s.direction_rev hs)).1
      j.hm j.ha j.hc (by linarith only [j.sum])
      (show 16*s.U*s.rev.U ≤ 4*target by
        have he := s.dir_g hs
        unfold g2 at he
        unfold target
        linarith only [he])
      (fun _ hm => s.pair_band_edge h hm)
      (fun _ hm => by
        have hg := s.rev.pair_band_edge hv hm
        rwa [s.invol] at hg)
  unfold joined mass2
  change 16*(j.m*s.same+j.a*s.U)*(j.m*s.rev.same+j.c*s.rev.U) ≤ _
  linarith only [hz]

lemma cauchy (hp : s.p=j.p) : (s.mass2 j)^2 ≤ s.mass2 s * j.mass2 j := by
  rw [s.mass2_form j,s.mass2_form s,j.mass2_form j,← hp]
  have h := mul_nonneg (mul_nonneg (sq_nonneg s.p)
    (sub_nonneg.mpr (show s.p^2≤1 from pow_le_one₀ s.hp.1 s.hp.2)))
      (sq_nonneg ((1-s.c)*j.a-(1-j.c)*s.a))
  linarith only [h]

lemma cauchy2 (hp : s.p=j.p) : (s.joined j)^2 ≤ s.joined s * j.joined j := by
  have h := mul_le_mul (s.cauchy j hp)
    (s.rev.cauchy j.rev (by simp [rev,hp])) (sq_nonneg _)
    (mul_nonneg (s.mass2_nn s) (j.mass2_nn j))
  unfold joined
  linarith only [h]

def blend (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : Signal where
  p := s.p
  a := (1-u)*s.a+u*j.a
  m := (1-u)*s.m+u*j.m
  c := (1-u)*s.c+u*j.c
  hp := s.hp
  ha := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) s.ha) (mul_nonneg hu.1 j.ha)
  hm := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) s.hm) (mul_nonneg hu.1 j.hm)
  hc := add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) s.hc) (mul_nonneg hu.1 j.hc)
  sum := by linarith only [congrArg (fun z : ℝ => z*(1-u)) s.sum,congrArg (fun z : ℝ => z*u) j.sum]

lemma interpolate {x y z w u R : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (h1 : R ≤ 16*x*y) (h2 : R ≤ 16*z*w) :
    R ≤ 16*((1-u)*x+u*z)*((1-u)*y+u*w) := by
  have cross : 2*R ≤ 16*(x*w+y*z) := by
    by_cases hr : 0 ≤ R
    · apply le_of_sq_le_sq _ (by positivity)
      linarith only [mul_le_mul h1 h2 hr (by positivity),sq_nonneg (x*w-y*z)]
    · linarith only [hr,mul_nonneg hx hw,mul_nonneg hy hz]
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1-u)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg u),
    mul_le_mul_of_nonneg_left cross (mul_nonneg (sub_nonneg.mpr hu.2) hu.1)]

lemma blend_right (v : Signal) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    {R : ℝ} (h1 : R ≤ v.joined s) (h2 : R ≤ v.joined j) :
    R ≤ v.joined (s.blend j u hu) := by
  have h := interpolate (v.mass2_nn s) (v.rev.mass2_nn s.rev)
    (v.mass2_nn j) (v.rev.mass2_nn j.rev) hu h1 h2
  simp only [joined,mass2,blend,rev] at h ⊢
  linarith only [h]

theorem band_both (hp : s.p=j.p) (h : target < s.joined j)
    (hs : lo ≤ s.level) : hi < s.level ∧ hi < j.level := by
  have h1 : hi < s.level := by
    by_contra! he
    exact not_lt.mpr (s.pair_band j ⟨hs,he⟩) h
  refine ⟨h1,?_⟩
  by_contra! hj
  let f (u : ℝ) := s.p*(1-s.p)*
    ((1-((1-u)*s.a+u*j.a))*(1-((1-u)*s.c+u*j.c)))
  have hc : Continuous f := by unfold f;fun_prop
  have h0 : f 0 = s.level := by simp [f,level]
  have h2 : f 1 = j.level := by simp [f,level,hp]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show hi ∈ Set.Icc (f 1) (f 0) by rw [h0,h2];exact ⟨hj,h1.le⟩)
  have hb : (s.blend j u hu).level ∈ Set.Icc lo hi := by
    change f u ∈ _
    rw [he];norm_num [lo,hi]
  have htop : 0 < s.joined j := lt_trans (by norm_num [target]) h
  rcases le_total (s.joined j) (s.joined s) with hh|hh
  · have h3 := s.blend_right j s u hu hh le_rfl
    rw [s.joined_comm (s.blend j u hu) rfl] at h3
    exact not_lt.mpr (h3.trans ((s.blend j u hu).pair_band s hb)) h
  · have h4 : s.joined j ≤ j.joined j := by
      by_contra! hn
      have h5 : 0 ≤ j.joined j :=
        mul_nonneg (mul_nonneg (by norm_num) (j.mass2_nn _)) (j.rev.mass2_nn _)
      linarith only [s.cauchy2 j hp,mul_le_mul_of_nonneg_right hh h5,
        mul_lt_mul_of_pos_left hn htop]
    have h3 := s.blend_right j j u hu (s.joined_comm j hp).le h4
    rw [j.joined_comm (s.blend j u hu) hp.symm] at h3
    exact not_lt.mpr (h3.trans ((s.blend j u hu).pair_band j hb)) h

end Wedge.Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
