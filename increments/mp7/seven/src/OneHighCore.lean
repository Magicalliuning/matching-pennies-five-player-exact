import OneHighBound
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Channel
variable {p : Bias} {t : Tab} {w j : ℝ}

def TallTip (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b → prob (p r.d) b≤prob (p r.f) b →
    4≤(ports p r.j).card ∧ v r t p b b<Solo.back t p b r.teamᶜ

theorem Least.tall_tip (ht : Least p t (value 7) w)
    (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : TallTip p t :=
  fun _ _ h ho => OneHigh.forced_large h ht ho hj he hv

theorem seven_tall_tip_iff (hx : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh _ =>
      (seven_hard_tips_iff hx he).mp hall p t m w h h' hn hh
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hx he hn) (remaining_tip h hx he hn)
      (h.narrow hx he hn) (h.hard_tips hx he hn) (h.tall_tip hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
