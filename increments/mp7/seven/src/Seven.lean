import Construction

namespace OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory
namespace Seven

def rootEq (r : ℝ) : Prop := 4 * r^7 = (1-r)^4 * (1+2*r)^3

lemma balance {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    rootEq r ↔ headScore 2 r (pairBias r) = tailScore 2 r (pairBias r) := by
  have h : 0 < 1+r := by linarith [hr.1]
  unfold headScore tailScore pairBias rootEq
  field_simp
  constructor <;> intro he <;> linarith only [he]

theorem root_exists : ∃ r ∈ Set.Ioo (0:ℝ) 1, rootEq r := by
  obtain ⟨r,hr,h⟩ := balanced_root 2 (by decide)
  exact ⟨r, hr, (balance hr).mpr h⟩

theorem seven_iff {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (h : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
    ∀ f : Profile 7, (∀ i, Measurable (f i)) →
      min (probAllHeads f) (probAllTails f) ≤ r^3 * (2*r^2/(1+r))^2 :=
  remaining_iff (n := 7) (by decide) (by decide) hr ((balance hr).mp h)

theorem seven_lower : value 7 ∈ upperBounds (groupPairsValues 2) :=
  main_lower 7 (by decide) (by decide)

end Seven
end OMA.S_matching_pennies_pairwise_shared_dice
