import InfoLeak
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction Information
#print axioms Information.kl_nonneg
#print axioms Information.chance_bound
#print axioms Information.normalize
#print axioms Information.log_cost
#print axioms Information.split
#print axioms Information.weak
#print axioms Information.tilt_support
#print axioms Information.dual_identity
#print axioms Information.select
#print axioms Information.interior
#print axioms Information.covered
#print axioms Information.decoder_valid
#print axioms Information.extract
#print axioms Information.realize
#print axioms Information.counter_iff
#print axioms Information.lower
#print axioms Information.upper
#print axioms Information.formula
#print axioms Information.odd_iff
#print axioms Information.sign_change
#print axioms Information.edge_step
#print axioms Information.pair_invariant
#print axioms Information.charge_bound
#print axioms Information.exact_charge
#check Information.counter_iff
#check Information.odd_iff
#check Information.formula
#check Information.pair_invariant
#check Information.exact_charge
example (n : ℕ) (hn : 2≤n) :
    IsLeast {w | ∃ P Q : Outcome n → ℝ, Law P ∧ Law Q ∧ Covers P Q ∧
      IsGreatest (potential P Q '' Set.Icc (0:ℝ) 1) w} (-Real.log (value n)) :=
  Information.formula hn
example (n : ℕ) (hn : 2≤n) (c : ℝ) (hc : c∈Set.Ioo (0:ℝ) 1) :
    Obstruction n c ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := Information.counter_iff hn hc
example (r : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1)
    (he : headScore 2 r (pairBias r)=tailScore 2 r (pairBias r)) :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ∀ P Q : Outcome 7 → ℝ, Law P → Law Q → Covers P Q →
        ∃ s∈Set.Icc (0:ℝ) 1, -Real.log (headScore 2 r (pairBias r))≤potential P Q s :=
  Information.odd_iff (by decide : Odd 7) (by decide) hr he
