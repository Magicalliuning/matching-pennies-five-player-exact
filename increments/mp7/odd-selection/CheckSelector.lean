import OddEquiv
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction OddKernel
#print axioms OddKernel.minimize
#print axioms OddKernel.expansion
#print axioms OddKernel.min_degree
#print axioms OddKernel.no_even
#print axioms OddKernel.connected
#print axioms OddKernel.no_pair
#print axioms Information.edge_sum
#print axioms Information.all_budget
#print axioms Information.calibrate
#print axioms OddKernel.reaches
#print axioms OddKernel.max_pay
#print axioms OddKernel.select
#print axioms OddKernel.obstruction_iff
#print axioms OddKernel.fixed_odd
#print axioms OddKernel.all_odd
#check Information.all_budget
#check Information.calibrate
#check OddKernel.select
#check OddKernel.obstruction_iff
#check OddKernel.all_odd
example (w : ℝ) (hw : IsGreatest (groupPairsValues 2) w) :
    Obstruction 7 w ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      w<min (probAllHeads f) (probAllTails f) :=
  obstruction_iff (by decide) (by decide) hw
example :
    (∀ n : ℕ, Odd n → 5 ≤ n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
    ∀ n : ℕ, Odd n → 5 ≤ n → ∀ w, IsGreatest (groupPairsValues ((n-3)/2)) w →
      ¬OddKernel.Obstruction n w := OddKernel.all_odd
