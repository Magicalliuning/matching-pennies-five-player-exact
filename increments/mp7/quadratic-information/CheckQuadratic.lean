import InfoGain
open OMA.S_matching_pennies_pairwise_shared_dice
open BinaryReduction BinaryReduction.Rigidity Information SignedPair
#print axioms Information.slope
#print axioms Information.ordered
#print axioms Information.pinsker
#print axioms Information.edge_kl
#print axioms Information.det_lower
#print axioms Information.project
#print axioms Information.floor_kl
#print axioms Information.log_to_slack
#print axioms Information.slack_of_budget
#print axioms Information.pair_slack
#print axioms Information.ordinary
#print axioms Information.equality
#print axioms Information.fail
#print axioms Information.no_price
#print axioms Information.retune
#print axioms Information.retune_game
#print axioms Information.balance_cross
#print axioms Information.balance
#print axioms Information.decompose
#print axioms Information.lower_face
#print axioms Information.choose_update
#print axioms Information.unique_peak
#print axioms Information.update
#print axioms Information.gain_pos
#print axioms Information.gain_bound
#print axioms Information.gain_price
#print axioms Information.improve_table
#print axioms Information.improve_game
#check Information.pair_slack
#check Information.retune
#check Information.unique_peak
#check Information.improve_table
#check Information.improve_game
example {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)} {c : ℝ}
    (hs : S.card=5) (hc : c∈Set.Ioo (0:ℝ) 1) (ht : Admissible t)
    (hx : 0<col p t S true) (hy : 0<col p t S false) (h : ¬Allows p t S c) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) :=
  retune_game (by omega) hc ht hx hy h
example {p : Die 7 → I} {t : Table 7} {S : Finset (Fin 7)}
    (hs : S.card=3) (ht : Admissible t) (hx : 0<col p t S true) (hy : 0<col p t S false) :
    let P := post p t S true
    let Q := post p t S false
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧ ∀ r∈Set.Ioo (0:ℝ) 1,
      floorPay p t S 2 r*Real.exp (gain 2 (gap p P Q r) (contrast P Q)) ≤
        min (probAllHeads f) (probAllTails f) :=
  improve_game (by omega) (by decide) ht hx hy
