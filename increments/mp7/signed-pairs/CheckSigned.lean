import SignedPeel
import SignedExample
open OMA.S_matching_pennies_pairwise_shared_dice
open SignedPair
#print axioms SignedPair.identity
#print axioms SignedPair.passes_iff
#print axioms SignedPair.product_step
#print axioms SignedPair.pair_copy
#print axioms SignedPair.pad
#print axioms SignedPair.realize
#print axioms SignedPair.equalize
#print axioms SignedPair.peel
#print axioms SignedPair.reduce
#print axioms SignedPair.counter_iff
#print axioms SignedPair.odd_iff
#print axioms SignedPair.all_odd_iff
#print axioms SignedPair.Example.orientation
#print axioms SignedPair.Example.fair11
#print axioms SignedPair.Example.legal
#print axioms SignedPair.Example.full
#print axioms SignedPair.Example.order_matters
#check SignedPair.passes_iff
#check SignedPair.product_step
#check SignedPair.counter_iff
#check SignedPair.all_odd_iff
example (n : ℕ) (hn : 2≤n) (c : ℝ) :
    Witness n c ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := SignedPair.counter_iff hn c
example :
    (∀ n : ℕ, Odd n → 5≤n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
      ∀ n : ℕ, Odd n → 5≤n → ∀ x∈Set.Ioo (0:ℝ) 1,
        headScore ((n-3)/2) x (pairBias x)=tailScore ((n-3)/2) x (pairBias x) →
        ¬Witness n (headScore ((n-3)/2) x (pairBias x)) := SignedPair.all_odd_iff
