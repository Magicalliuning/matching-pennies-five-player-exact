import HighTriangle
import EqualCore

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
namespace Rebalance
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool}
    {w j x y s h k τ : ℝ}

/-- Necessary quantitative conditions for an ordered pair of unequal spokes. -/
structure Restrictions (x y s h k τ : ℝ) : Prop where
  interior : τ ∈ Set.Ioo (0:ℝ) 1
  balance : OneHigh.massD x y s h k*τ = TwoHigh.meanNum x y s
  cubic : x*y*τ < h*k →
    (x*y*(s+τ*(1-s))+τ*(x*h+y*k))^3 < 27*(x*y*τ)^2*h*k
  skew : τ*(1-y)*(y*k-x*h)^2 < x*y*(1-s)*(1-τ)
  first : x*(1-max y τ)*(τ*h-y)^2 < x*y*(1-s)*(1-τ)
  second : y*(1-max x τ)*(τ*k-x)^2 < x*y*(1-s)*(1-τ)

lemma normalize (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0<s) (ho : x≤y) (hh : h ∈ Set.Ioc (0:ℝ) 1) (hk : k ∈ Set.Ioc (0:ℝ) 1)
    (hz : τ ∈ Set.Ioo (0:ℝ) 1)
    (hl : OneHigh.massD x y s h k*τ = TwoHigh.meanNum x y s)
    (ht : trials (x*y*τ) (J x y s) h k) :
    Restrictions x y s h k τ := by
  unfold OneHigh.massD TwoHigh.meanNum theta at hl
  have he : J x y s-tail h k x y τ=x*y*(1-s)*(1-τ) := by
    unfold J dark span off tail
    linarith only [hl]
  obtain ⟨h1,h2,h3⟩ := necessary hx hy hz hh hk ho ht
  refine ⟨hz,hl,?_,h1.trans_eq he,h2.trans_eq he,h3.trans_eq he⟩
  intro hsmall
  have hj : J x y s≤1 :=
    (sub_le_self (span x y) (mul_pos (off_pos hx hy) (mul_pos (mul_pos hx.1 hy.1) hs)).le).trans
      (sub_le_self _ (mul_pos hx.1 hy.1).le)
  have hc := (trials_iff hh hk (mul_pos (mul_pos hx.1 hy.1) hz.1) hsmall hj).mp ht
  have hid : 1-J x y s+x*y*τ*(h+k)=x*y*(s+τ*(1-s))+τ*(x*h+y*k) := by
    unfold J dark span off
    linarith only [hl]
  rwa [hid] at hc

lemma from_game (H : Live p t r b) (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7)
    (S : OneHigh.State r t p b x y s h k) :
    ∃ τ, τ*a r t p b b=averageT r t p b ∧ Restrictions x y s h k τ := by
  have ha := S.base.apos.trans S.above
  let τ := averageT r t p b/a r t p b b
  have hz : τ∈Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos S.base.apos ha,(div_lt_one ha).mpr S.above⟩
  have hz' : τ*a r t p b b=averageT r t p b := div_mul_cancel₀ _ ha.ne'
  have hl : OneHigh.massD x y s h k*τ = TwoHigh.meanNum x y s := by
    apply mul_right_cancel₀ ha.ne'
    rw [mul_assoc,hz',S.link]
  obtain ⟨h1,h2,h3,h4⟩ := S.extreme
  have hs := S.base.range.1
  refine ⟨τ,hz', normalize S.base.xpos S.base.ypos hs S.order
    ⟨(mul_pos S.base.ypos.1 hs).trans h1,h3⟩
    ⟨(mul_pos S.base.xpos.1 hs).trans h2,h4⟩ hz hl ?_⟩
  intro X Y Z hX hY hZ hP
  have hf : value 7 ≤ X*Y*Z*a r t p b b := by
    rw [hP,mul_assoc,hz',S.base.front]
  have hu := H.test ht hj he hv hX hY hZ hf
  rw [S.ha,S.hb,S.base.back] at hu
  apply lt_of_mul_lt_mul_right _ S.base.bpos.le
  unfold tail J
  unfold Porch.part at hu
  linarith only [hu]

end Rebalance

def ScreenedTips (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    x≤y → ∃ s h k τ, OneHigh.State r t p b x y s h k ∧
      τ*a r t p b b=averageT r t p b ∧ Rebalance.Restrictions x y s h k τ

theorem Least.screened {p : Bias} {t : Tab} {w j : ℝ} (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : ScreenedTips p t := by
  intro r b H
  dsimp only
  intro ho
  obtain ⟨s,h,k,S⟩ := OneHigh.State.build H ht ho
  obtain ⟨τ,hτ,hR⟩ := Rebalance.from_game H ht hj he hv S
  exact ⟨s,h,k,τ,S,hτ,hR⟩

theorem seven_screened_iff {j : ℝ} (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh hu he' _ =>
      (seven_unequal_iff hj he).mp hall p t m w h h' hn hh hu he'
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hj he hn) (remaining_tip h hj he hn)
      (h.narrow hj he hn) (h.hard_tips hj he hn) (h.tall_tip hj he hn)
      (h.unequal_tip hj he hn) (h.screened hj he hn))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
