import PairShape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
open Wedge
noncomputable section
variable {a b c x y p t m : ℝ}

lemma phi_mono (hp : p ∈ Set.Icc (1/3:ℝ) 1) (hx : 1/2 ≤ x) (hxy : x ≤ y) :
    Phi p x ≤ Phi p y := by
  let s := x+y
  let d := y-x
  let r := 1-p^2
  have hs : 0 ≤ s := by unfold s;linarith
  have h0 : 0 ≤ d := sub_nonneg.mpr hxy
  have hr : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by linarith [hp.1]) hp.2)
  have hu : 0 ≤ 1-9*r/8 := by
    unfold r
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) hp.1 2]
  have hv : 0 ≤ s-1 := by unfold s;linarith
  have he : Phi p y - Phi p x = 16*(1-p)^2*d*
      (s*(1-9*r/8+r/2*(s-3/2)^2)+r/2*(s-1)*d^2) := by
    unfold Phi d r s
    ring
  rw [←sub_nonneg,he]
  positivity

lemma psi_t (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : 1/2 ≤ x) (hxy : x ≤ y) :
    Psi p x ≤ Psi p y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 := hx0.trans hxy
  have hp0 := hp.1
  have h0 : 1 ≤ 2-p+2*p^2 := by linarith only [hp.2,sq_nonneg p]
  have h1 : 1 ≤ x+y + (x^2+x*y+y^2) := by
    linarith only [hx,hxy, sq_nonneg x,mul_nonneg hx0 hy0,sq_nonneg y]
  have h2 : 0 ≤ -1+2*p+2*p^2+(2-p+2*p^2)*(x+y+(x^2+x*y+y^2)) := by
    linarith only [hp0,sq_nonneg p,mul_le_mul h0 h1 zero_le_one (zero_le_one.trans h0)]
  unfold Psi
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h2]

lemma psi_p (ha : 1/4 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) : Psi a t ≤ Psi b t := by
  have h1 : 0 ≤ (b-a)*(2*(a+b)-1) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  have h2 : 0 ≤ (b-a)*(2+2*(a+b)) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  unfold Psi
  linarith only [mul_nonneg h1 (show 0 ≤ t^2+t^3 by positivity),mul_nonneg h2 ht]

lemma psi_mid (hp : p ∈ Set.Icc (1/3:ℝ) (1/2)) (ht : 9/10 ≤ t)
    (h : tau < Phi p (t^3)) : 0 ≤ Psi p t := by
  rcases lt_or_ge p (39/100) with h1|h1
  · have h2 : 1/2 ≤ line p := by unfold line;linarith
    have h3 : line p ≤ t := by
      by_contra! hv
      exact not_lt.mpr ((phi_mono ⟨hp.1,by linarith [hp.2]⟩
        (show 1/2 ≤ t^3 by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) ht 3])
        (pow_le_pow_left₀ (by linarith) hv.le 3)).trans (line_phi hp.1 h1)) h
    exact (line_psi hp.1 h1).trans (psi_t ⟨by linarith [hp.1],by linarith [hp.2]⟩ h2 h3)
  · exact le_trans (by norm_num [Psi] : 0 ≤ Psi (39/100) (9/10))
      ((psi_p (by norm_num) h1 (by norm_num)).trans
        (psi_t ⟨by linarith [hp.1],by linarith [hp.2]⟩ (by norm_num) ht))

lemma chord_factor {r z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h0 : 0 ≤ r) (h1 : r*(1+t) ≤ 1+t+t^2)
    (h2 : 3*p*t^2+2*(1-t^2) ≤ r^2) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (1-t^3)^2 - 3*p*t^2*(1-t^2)^2 - (1+z)*(1-t^2)^3 := by
  have ht0 := sub_nonneg.mpr (show t^2 ≤ 1 from pow_le_one₀ ht.1 ht.2)
  have he : r*(1-t^2) ≤ 1-t^3 := by
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ht.2)]
  linarith only [pow_le_pow_left₀ (mul_nonneg h0 ht0) he 2,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (1-t^2)),
    mul_le_mul_of_nonneg_right hz.2 (pow_nonneg ht0 3)]

lemma chord {z : ℝ} (hp : p ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h : 0 ≤ Psi p t)
    (hf : 0 ≤ (1-t^3)^2 - 3*p*t^2*(1-t^2)^2 - (1+z)*(1-t^2)^3) :
    (z*(1-t^3))^2 + p^3*t^3*(2*(z*(1-t^3))+t^3) ≤ (p*t^2+z*(1-t^2))^3 := by
  have he : (p*t^2+z*(1-t^2))^3-((z*(1-t^3))^2+p^3*t^3*(2*(z*(1-t^3))+t^3)) =
      z*(1-p)*t^2*(1-t)*Psi p t +
      z*(1-z)*((1-t^3)^2-3*p*t^2*(1-t^2)^2-(1+z)*(1-t^2)^3) := by
    unfold Psi
    ring
  rw [← sub_nonneg,he]
  have h0 := hz.1
  have hx := sub_nonneg.mpr hp
  have hy := sub_nonneg.mpr ht.2
  have hu := sub_nonneg.mpr hz.2
  positivity

lemma control {z : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (h : 0 ≤ Psi p t)
    (hcase : (p ≤ 2/3 ∧ 9/10 ≤ t) ∨ (p ≤ 71/100 ∧ 19/20 ≤ t)) :
    (z*(1-t^3))^2 + p^3*t^3*(2*(z*(1-t^3))+t^3) ≤ (p*t^2+z*(1-t^2))^3 := by
  apply chord hp.2 ht hz h
  rcases hcase with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply chord_factor (r:=71/50) ht (by norm_num) _ _ hz
    · linarith only [h2,sq_nonneg (t-9/10)]
    · linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]
  · apply chord_factor (r:=731/500) ht (by norm_num) _ _ hz
    · linarith only [h2,sq_nonneg (t-19/20)]
    · linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg t),pow_le_one₀ ht.1 ht.2 (n:=2)]

def cubic (p a m : ℝ) := a^2+p^3*m*(2*a+m)

lemma diagonal_cubic (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+m+c=1)
    (hu : hi ≤ p*(1-p)*((1-a)*(1-c))) (hd : tau < diagonal p a c) :
    cr (cubic p a m)+cr (cubic (1-p) c m) ≤ 1 := by
  obtain ⟨hm1,hphi,hcase⟩ := symm_range hp hm ha hc hs hu hd
  let t := cr m
  have ht : t^3=m := cr_cube hm.1
  have ht0 : 0 ≤ t := cr_nonneg hm.1
  have ht1 : t ≤ 1 := cube_le ht0 (by rw [ht,one_pow];exact hm.2)
  have ht2 : 9/10 ≤ t := cube_le (by norm_num)
    (by rw [ht];linarith only [hm1])
  have h1 : 0 ≤ Psi p t ∧ ((1-p ≤ 2/3 ∧ 9/10 ≤ t) ∨
      (1-p ≤ 71/100 ∧ 19/20 ≤ t)) := by
    rcases hcase with h|⟨hl,hh⟩
    · exact ⟨psi_mid ⟨h,hp.2⟩ ht2 (by rwa [ht]),.inl ⟨by linarith,ht2⟩⟩
    · have hg : 19/20 ≤ t := cube_le (by norm_num) (by rw [ht];linarith only [hh])
      exact ⟨le_trans (by norm_num [Psi] : 0 ≤ Psi (29/100) (19/20))
        ((psi_p (by norm_num) hl (by norm_num)).trans
          (psi_t ⟨hp.1,by linarith [hp.2]⟩ (by norm_num) hg)),.inr ⟨by linarith,hg⟩⟩
  have hx : 1/4 ≤ p := by rcases hcase with h|h; linarith;linarith [h.1]
  have h2 : 0 ≤ Psi (1-p) t := h1.1.trans (psi_p hx (by linarith [hp.2]) ht0)
  obtain ⟨z,hz,hza,hzc⟩ : ∃ z ∈ Set.Icc (0:ℝ) 1, a=z*(1-t^3) ∧ c=(1-z)*(1-t^3) := by
    rcases hm.2.eq_or_lt with h|h
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩
    · have h0 := sub_pos.mpr h
      refine ⟨a/(1-m),⟨div_nonneg ha h0.le,(div_le_one h0).mpr (by linarith)⟩,?_,?_⟩
      · rw [ht,div_mul_cancel₀ _ h0.ne']
      · rw [ht,sub_mul,one_mul,div_mul_cancel₀ _ h0.ne'];linarith
  have hR : 0 ≤ 1-p := by linarith [hp.2]
  have hL := hp.1
  have hM := hm.1
  have hU : 0 ≤ cubic p a m := by unfold cubic; positivity
  have hV : 0 ≤ cubic (1-p) c m := by unfold cubic; positivity
  have hp1 : cr (cubic p a m) ≤ p*t^2+z*(1-t^2) := by
    apply cube_le (cr_nonneg hU)
    rw [cr_cube hU,cubic,hza,← ht]
    exact control ⟨hL,by linarith [hp.2]⟩ ⟨ht0,ht1⟩ hz h1.1 (.inl ⟨by linarith [hp.2],ht2⟩)
  have hp2 : cr (cubic (1-p) c m) ≤ (1-p)*t^2+(1-z)*(1-t^2) := by
    apply cube_le (cr_nonneg hV)
    rw [cr_cube hV,cubic,hzc,← ht]
    exact control ⟨hR,by linarith⟩ ⟨ht0,ht1⟩ ⟨by linarith [hz.2],by linarith [hz.1]⟩ h2 h1.2
  linarith only [hp1,hp2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
