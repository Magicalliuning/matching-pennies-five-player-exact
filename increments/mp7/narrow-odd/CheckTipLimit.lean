import TipLimit
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms OddKernel.no_triangle_component
#print axioms OddKernel.lower_if_not_high
#print axioms OddKernel.density
#print axioms OddKernel.loss
#print axioms OddKernel.lower_if_bent
#print axioms OddKernel.streamline
#print axioms OddKernel.sole_equality
#print axioms OddKernel.narrow_iff
#print axioms OddKernel.narrow_fixed
#print axioms OddKernel.narrow_all
#check OddKernel.streamline
#check OddKernel.sole_equality
#check OddKernel.narrow_iff
#check OddKernel.narrow_all

example :
    (∀ n : ℕ, Odd n → 5≤n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
    ∀ n : ℕ, Odd n → 5≤n → ∀ w, IsGreatest (groupPairsValues ((n-3)/2)) w →
      ¬OddKernel.Narrow n w :=
  OddKernel.narrow_all
example {w : ℝ} (hw : IsGreatest (groupPairsValues 2) w) :
    OddKernel.Narrow 7 w ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      w<min (probAllHeads f) (probAllTails f) :=
  OddKernel.narrow_iff (by decide) (by decide) hw
