import QuarticCert
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Four Wedge
noncomputable section

variable {p m a c : ℝ}
lemma one_side (hp : p∈Set.Icc (0:ℝ) (1/2)) (hm : m∈Set.Icc (0:ℝ) 1)
    (ha : 0≤a) (hc : 0≤c) (hs : a+m+c=1)
    (hu : hi ≤ p*(1-p)*((1-a)*(1-c))) (hd : 161/200<diagonal p a c) :
    256*fourth p a m*fourth (1-p) c m ≤ 1 := by
  obtain ⟨hm',_,hr⟩ := symm_range hp hm ha hc hs hu
    (lt_trans (by norm_num [tau]) hd)
  have hp' : 29/100≤p := hr.elim (fun h => by linarith) And.left
  have hx := arm_max ⟨by linarith only [hp'],hp.2⟩ (by linarith only [hm']) ha hc hs
  have hv : 0≤2*m^2-1 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤73/100) hm' 2]
  have hh : 161/200<Phi p m := by
    linarith only [hd,hx,mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num : (0:ℝ)≤4) ha) hc) hv]
  exact (chord hp rfl ⟨hm',hm.2⟩ ha hc hs).trans (region ⟨hp',hp.2⟩ ⟨hm',hm.2⟩ hh)

def val4 (r a b c d : ℝ) := r^4*((1-c)*(1-d))+(1-r^4)*(a*b)
variable (s j : Signal)

lemma diag (h : hi ≤ s.level) (hd : 161/200<diagonal s.p s.a s.c) :
    256*fourth s.p s.a s.m*fourth (1-s.p) s.c s.m ≤ 1 := by
  rcases le_total s.p (1/2) with hl|hl
  · exact one_side ⟨s.hp.1,hl⟩ ⟨s.hm,s.wm⟩ s.ha s.hc s.sum h hd
  have he : 161/200<diagonal (1-s.p) s.c s.a := by
    unfold diagonal at hd ⊢
    rw [sub_sub_cancel,mul_assoc,mul_comm _ (s.p^2*_+_),←mul_assoc]
    exact hd
  have hf := one_side ⟨sub_nonneg.mpr s.hp.2,by linarith only [hl]⟩
    ⟨s.hm,s.wm⟩ s.hc s.ha (by linarith only [s.sum])
    (s.level_rev.symm ▸ h : hi ≤ s.rev.level) he
  rw [sub_sub_cancel,mul_right_comm] at hf
  exact hf

lemma mid : val4 s.p s.a j.a s.c j.c≤fourth s.p (s.mid j).a (s.mid j).m := by
  have h := s.mid_moment j ⟨pow_nonneg s.hp.1 4,pow_le_one₀ s.hp.1 s.hp.2⟩
  have he : 1-(s.mid j).c=(s.mid j).a+(s.mid j).m := by linarith only [(s.mid j).sum]
  rw [he] at h
  unfold val4 fourth
  linarith only [h]

lemma nn : 0≤val4 s.p s.a j.a s.c j.c :=
  add_nonneg (mul_nonneg (pow_nonneg s.hp.1 _)
      (mul_nonneg (sub_nonneg.mpr s.wc) (sub_nonneg.mpr j.wc)))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ s.hp.1 s.hp.2)) (mul_nonneg s.ha j.ha))

theorem both (hp : s.p=j.p) (hs : Wide.lo≤s.level) (hd : 161/200<s.joined j) :
    256*val4 s.p s.a j.a s.c j.c*val4 (1-s.p) s.c j.c s.a j.a≤1 := by
  have hw := s.wide_both j hp (lt_trans (by norm_num [Wide.bar]) hd) hs
  have ht : Four.hi ≤ Wide.hi := by norm_num [Four.hi,Wide.hi]
  have h := diag (s.mid j) (s.mid_level j hp (ht.trans hw.1.le) (ht.trans hw.2.le))
      (hd.trans_le (s.mid_dominates j))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mid s j) (by norm_num : (0:ℝ)≤256))
    (mid s.rev j.rev) (nn s.rev j.rev)
    (mul_nonneg (by norm_num) ((nn s j).trans (mid s j)))).trans h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
