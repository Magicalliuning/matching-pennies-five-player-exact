import SoloNumbers
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {S : Team} {b : Bool}
  {F G : Kernel} {x y h : ℝ} {i j k : Player}

namespace Solo

theorem Study.impossible (H : Study p t S b F G x y h) (ho : x≤y) : False := by
  have hx := H.valid.xpos
  have hy := H.valid.ypos
  have ht : 1-x ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have hu : 1-y ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩
  have he : rim (1-x) (1-y)=span x y := by unfold rim span;ring
  rcases le_or_gt (span x y) (2/25) with hl|hl
  · have hh := H.easy
    linarith only [necessary_product,hh,show 8*(x*y)*span x y ≤ 8*(23/25)*(2/25) by
      have h0 : 0 ≤ 2/25 - span x y := sub_nonneg.mpr hl
      have h1 : 0 ≤ 23/25 - span x y := by linarith only [hl]
      unfold span at *
      linarith only [mul_nonneg h0 h1]]
  rcases le_or_gt (span x y) (23/25) with h0|h0
  · obtain ⟨k,g,hc⟩ := Solo.choose ht hu (by linarith) (by rw [he];exact ⟨hl,h0⟩)
    rw [he] at hc
    exact H.stop hc
  have hh := H.easy
  unfold span at h0 hh
  linarith only [necessary_product,hh,mul_nonneg
    (show 0 ≤ 2/25-x*y by linarith only [h0]) (show 0 ≤ 23/25-x*y by linarith only [h0])]

theorem OpenTip.impossible (hr : OpenTip p r) (ht : Least p t (value 7) w) : False := by
  obtain ⟨u,S,b,F,G,x,y,h,H,ho⟩ := hr.study ht
  exact H.impossible ho

end Solo

namespace Wire

def ClosedTips (p : Bias) :=
  ∀ (i j k : Player), (ports p i).card=2 → Link p i j → Link p i k → j≠k → Link p j k

theorem closed_tips (ht : Least p t (value 7) w) : ClosedTips p := by
  intro i j k hi hj hk hjk
  obtain ⟨l,hl,hjl,h⟩ := second_neighbor hj hi
  have hkl : k=l := (h k hk).resolve_left hjk.symm
  subst k
  refine ⟨hjl,?_⟩
  by_contra h0
  let r : Triangle := ⟨j,l,i,hjl,hl.1.symm,hj.1⟩
  have ha : Solo.OpenTip p r := ⟨h,hj.2,hl.flip.2,h0⟩
  exact ha.impossible ht
end Wire

theorem seven_closed_tips_iff {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), FreeCases p t v w → Adjacent p t →
        SeparatedTips p → ClosedTips p → v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w h h1 h2 _ => (seven_separated_iff hx he).mp hall p t v w h h1 h2
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.free_cases hx he hn)
      (adjacent_of_high h hx he hn) (split_tips h hx he hn) (closed_tips h))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
