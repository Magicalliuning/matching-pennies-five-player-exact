import PairChord

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
open Four

lemma cr_mono {x y : ℝ} (h : 0 ≤ x) (h' : x ≤ y) : cr x ≤ cr y :=
  cube_le (cr_nonneg h) (by rw [cr_cube h,cr_cube (h.trans h')];exact h')

namespace Wedge.Signal
variable (s j : Signal)

def mid := s.blend j (1/2) (by constructor <;> norm_num)

lemma mid_level (hp : s.p=j.p) (h1 : hi ≤ s.level) (h2 : hi ≤ j.level) :
    hi ≤ (s.mid j).level := by
  have h3 : 0 ≤ s.p*(1-s.p) := mul_nonneg s.hp.1 (sub_nonneg.mpr s.hp.2)
  unfold level at h1 h2
  rw [←hp] at h2
  have he := interpolate
    (mul_nonneg h3 (sub_nonneg.mpr s.wa)) (sub_nonneg.mpr s.wc)
    (mul_nonneg h3 (sub_nonneg.mpr j.wa)) (sub_nonneg.mpr j.wc)
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (R:=16*hi) (by linarith only [h1]) (by linarith only [h2])
  simp only [level,mid,blend]
  linarith only [he]

lemma mid_moment {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    u*((1-s.c)*(1-j.c))+(1-u)*(s.a*j.a) ≤
      u*(1-(s.mid j).c)^2+(1-u)*(s.mid j).a^2 := by
  simp only [mid,blend]
  linarith only [mul_nonneg hu.1 (sq_nonneg (s.c-j.c)),
    mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg (s.a-j.a))]

lemma mid_dominates :
    s.joined j ≤ diagonal s.p (s.mid j).a (s.mid j).c := by
  have h := s.mid_moment j ⟨sq_nonneg s.p,pow_le_one₀ s.hp.1 s.hp.2⟩
  have h' := s.rev.mid_moment j.rev
    ⟨sq_nonneg s.rev.p,pow_le_one₀ s.rev.hp.1 s.rev.hp.2⟩
  rw [←s.mass2_form] at h
  rw [←s.rev.mass2_form] at h'
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)) h'
    (s.rev.mass2_nn _) (mul_nonneg (by norm_num) ((s.mass2_nn j).trans h))

lemma mid_cube :
    pairExpr s.p s.a j.a s.c j.c ≤ cubic s.p (s.mid j).a (s.mid j).m := by
  have h := s.mid_moment j ⟨pow_nonneg s.hp.1 3,pow_le_one₀ s.hp.1 s.hp.2⟩
  have he : 1-(s.mid j).c=(s.mid j).a+(s.mid j).m := by linarith only [(s.mid j).sum]
  rw [he] at h
  unfold pairExpr cubic
  linarith only [h]

lemma cubic_both (h : hi ≤ s.level) (hd : tau < diagonal s.p s.a s.c) :
    cr (cubic s.p s.a s.m) + cr (cubic (1-s.p) s.c s.m) ≤ 1 := by
  rcases le_total s.p (1/2) with hh|hh
  · exact diagonal_cubic ⟨s.hp.1,hh⟩ ⟨s.hm,s.wm⟩ s.ha s.hc s.sum h hd
  have he : tau < diagonal (1-s.p) s.c s.a := by
    unfold diagonal at hd ⊢
    rw [sub_sub_cancel,mul_assoc,mul_comm _ ((s.p)^2*_+_),←mul_assoc]
    exact hd
  have hf := diagonal_cubic ⟨sub_nonneg.mpr s.hp.2,by linarith⟩
    ⟨s.hm,s.wm⟩ s.hc s.ha (by linarith only [s.sum]) (s.level_rev.symm ▸ h : hi ≤ s.rev.level) he
  rwa [sub_sub_cancel,add_comm] at hf

theorem mid_roots (hp : s.p=j.p) (h1 : hi ≤ s.level) (h2 : hi ≤ j.level)
    (hd : tau < s.joined j) :
    cr (pairExpr s.p s.a j.a s.c j.c) + cr (pairExpr (1-s.p) s.c j.c s.a j.a) ≤ 1 := by
  have nn (a b : Signal) : 0 ≤ pairExpr a.p a.a b.a a.c b.c :=
    add_nonneg (mul_nonneg (pow_nonneg a.hp.1 _)
      (mul_nonneg (sub_nonneg.mpr a.wc) (sub_nonneg.mpr b.wc)))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ a.hp.1 a.hp.2)) (mul_nonneg a.ha b.ha))
  exact le_trans (add_le_add (cr_mono (nn s j) (s.mid_cube j))
    (cr_mono (nn s.rev j.rev) (s.rev.mid_cube j.rev)))
      ((s.mid j).cubic_both (s.mid_level j hp h1 h2) (hd.trans_le (s.mid_dominates j)))

end Wedge.Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
