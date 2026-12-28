import PricePoly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
namespace Wedge.Signal
variable (s j : Signal)

def charge :=
  4*s.p*(1-s.p)*(1+price s.p*(s.a*j.a)+price (1-s.p)*(s.c*j.c))

lemma charge_rev : s.rev.charge j.rev = s.charge j := by
  simp only [charge,rev,sub_sub_cancel]
  ring

lemma charge_mid (hp : s.p ∈ Set.Ioo (0:ℝ) 1) :
    s.charge j ≤ (s.mid j).charge (s.mid j) := by
  have hq : 1-s.p ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 4*s.p*(1-s.p) from
    mul_nonneg (mul_nonneg (by norm_num) hp.1.le) hq.1.le)
  simp only [mid,blend]
  linarith only [mul_nonneg (price_nn hp) (sq_nonneg (s.a-j.a)),
    mul_nonneg (price_nn hq) (sq_nonneg (s.c-j.c))]

lemma charge_half (hp : s.p ∈ Set.Ioo (0:ℝ) 1) (hp' : s.p ≤ 1/2) :
    s.p*s.charge s ≤ Wide.overCost s.p s.m := by
  have hq := sub_pos.mpr hp.2
  have ha : s.a*s.a+s.c*s.c ≤ (1-s.m)^2 := by
    rw [show 1-s.m=s.a+s.c by linarith only [s.sum]]
    linarith only [mul_nonneg s.ha s.hc]
  have hu : 1+price s.p*(s.a*s.a)+price (1-s.p)*(s.c*s.c) ≤ 1+price s.p*(1-s.m)^2 := by
    linarith only [mul_le_mul_of_nonneg_left ha (price_nn hp),
      mul_le_mul_of_nonneg_right (price_dec hp.1 (show s.p≤1-s.p by linarith)) (mul_nonneg s.hc s.hc)]
  have hp0 := hp.1
  have he : s.p*(4*s.p*(1-s.p)*(1+price s.p*(1-s.m)^2)) = Wide.overCost s.p s.m := by
    unfold price Wide.overCost
    field_simp
  rw [←he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hp0.le

lemma charge_diag_low (hp : s.p ≤ 1/2) (hl : Four.hi ≤ s.level)
    (hd : Wide.bar < Four.diagonal s.p s.a s.c) :
    s.charge s + 5/8*Four.diagonal s.p s.a s.c ≤ 13/8 := by
  have ht : Four.tau < Four.diagonal s.p s.a s.c :=
    lt_trans (by norm_num [Four.tau,Wide.bar]) hd
  obtain ⟨hm,_,hc⟩ := Four.symm_range ⟨s.hp.1,hp⟩ ⟨s.hm,s.wm⟩ s.ha s.hc s.sum hl ht
  have h0 : 29/100 ≤ s.p := by rcases hc with h|h;linarith;exact h.1
  have h1 := Four.arm_max (p:=s.p) ⟨by linarith,hp⟩ (by linarith : 3/5 ≤ s.m)
    s.ha s.hc s.sum
  have h2 : Four.diagonal s.p s.a s.c ≤ Four.Phi s.p s.m := by
    have hx : 0 ≤ 2*s.m^2-1 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤73/100) hm 2]
    linarith only [h1,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) s.ha) s.hc) hx]
  have h3 := Wide.price_region ⟨h0,hp⟩ ⟨hm,s.wm⟩ (hd.trans_le h2)
  unfold Wide.budget at h3
  have hp0 : 0 < s.p := by linarith
  apply le_of_mul_le_mul_left _ hp0
  linarith only [h3,mul_le_mul_of_nonneg_left h2 hp0.le,s.charge_half ⟨hp0,by linarith⟩ hp]

lemma charge_diag (hl : Four.hi ≤ s.level)
    (hd : Wide.bar < Four.diagonal s.p s.a s.c) :
    s.charge s + 5/8*Four.diagonal s.p s.a s.c ≤ 13/8 := by
  rcases le_total s.p (1/2) with h|h
  · exact s.charge_diag_low h hl hd
  have he : Four.diagonal s.rev.p s.rev.a s.rev.c = Four.diagonal s.p s.a s.c := by
    simp only [Four.diagonal,rev,sub_sub_cancel]
    ring
  have hh := s.rev.charge_diag_low (show 1-s.p ≤ 1/2 by linarith)
    (by rw [s.level_rev];exact hl) (by rw [he];exact hd)
  rwa [s.charge_rev,he] at hh

lemma charge_bound (hp : s.p=j.p) (hs : Four.hi ≤ s.level) (hj : Four.hi ≤ j.level)
    (hd : Wide.bar < s.joined j) :
    s.charge j + 5/8*s.joined j ≤ 13/8 := by
  have h1 := s.mid_dominates j
  have h2 := (s.mid j).charge_diag (s.mid_level j hp hs hj) (hd.trans_le h1)
  have ho := s.open_dir ((show Four.lo ≤ Four.hi by norm_num [Four.lo,Four.hi]).trans hs)
  exact le_trans (add_le_add (s.charge_mid j ho) (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2

end Wedge.Signal

def dfactor (t : Tab) (p : Bias) (G : Team) := 16 * lossSq t p G

theorem Duo.price_bound {p : Bias} {t : Tab} {F : Team} (h : Duo p t F) (ht : Admissible t) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, wgt t p F x + 5/8*dfactor t p F ≤ 13/8 := by
  obtain ⟨i,j,rfl,hg⟩ := h
  let d := spoke i j
  let s := sig p ht i d true
  let k := sig p ht j d true
  have he := hg.2
  have hu := hg.heavy ht
  rw [dose_level p ht,dose_level p ht,spoke_symm hg.1.1] at hu
  have h1 : Four.hi ≤ s.level :=
    (show Four.hi ≤ Wide.hi by norm_num [Four.hi,Wide.hi]).trans hu.1.le
  have h2 : Four.hi ≤ k.level :=
    (show Four.hi ≤ Wide.hi by norm_num [Four.hi,Wide.hi]).trans hu.2.le
  have hp : (p d:ℝ) ∈ Set.Ioo (0:ℝ) 1 :=
    s.open_dir ((show Four.lo ≤ Four.hi by norm_num [Four.lo,Four.hi]).trans h1)
  have heq : dfactor t p {i,j}=s.joined k := by
    rw [dfactor,sq_pair hg.1.1 ht,spoke_symm hg.1.1]
  have hw : wgt t p {i,j} (p d) ≤ s.charge k :=
    mul_le_mul_of_nonneg_left (shield_ms hg.1.1 t p hp)
      (mul_nonneg (mul_nonneg (by norm_num) hp.1.le) (sub_nonneg.mpr hp.2.le))
  change Wide.bar < dfactor t p {i,j} at he
  refine ⟨_,hp,?_⟩
  rw [heq] at he ⊢
  exact (add_le_add hw le_rfl).trans (s.charge_bound k rfl h1 h2 he)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
