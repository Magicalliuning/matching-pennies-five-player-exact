import InfoWeightedIff
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction Information
#print axioms Information.price_cont
#print axioms Information.weighted_choice
#print axioms Information.weighted_lower
#print axioms Information.weighted_realize
#print axioms Information.charge_necessary
#print axioms Information.post_hits
#print axioms Information.account
#print axioms Information.budget
#print axioms Information.odds
#print axioms Information.pair_budget
#print axioms Information.cost_shift
#print axioms Information.weighted_iff
#print axioms Information.return_profile
#check Information.pair_budget
#check Information.weighted_iff
#check Information.return_profile
example {S : Finset (Fin 7)} (c : ℝ) (hc : c∈Set.Ioo (0:ℝ) 1) (hs : S.card=5) (h : Below S 1 c) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) :=
  return_profile hc (by omega) h
example {n : ℕ} {S : Finset (Fin n)} (k : ℕ) (hn : 2≤n) (hk : n=S.card+2*k)
    (P Q : Outcome n → ℝ) (hp : Law P) (hq : Law Q) (hs : Hits S P Q) :
    ∃ s∈Set.Icc (0:ℝ) 1, -Real.log (value n)≤potential P Q s+k*bitEntropy s :=
  charge_necessary hp hq hs hn hk
