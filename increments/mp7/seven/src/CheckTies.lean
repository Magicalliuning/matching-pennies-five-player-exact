import TieNetwork
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven Seven.Residual
#print axioms Pool.Ties.roots_mem
#print axioms Pool.Ties.peak
#print axioms Pool.Ties.at_switch
#print axioms Pool.Ties.split_price
#print axioms Pool.Ties.size
#print axioms Pool.Ties.switch_mem
#print axioms Pool.Ties.q_mem
#print axioms Pool.Ties.r_mem
#print axioms Pool.Ties.pass_iff
#print axioms Pool.Ties.finite_iff
#print axioms Pool.finite_all
#print axioms Pool.allCuts_iff
#print axioms Pool.failed
#print axioms Residual.cut_iff
#print axioms Residual.seven_cut_iff
#check Pool.Ties.size
#check Pool.finite_all
#check Residual.seven_cut_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ CutCounter j := seven_cut_iff
example (p : Bias) (t : Tab) {v : ℝ} (hv : 0<v) (h : ¬Pool.AllCuts p t v) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧ v<min (probAllHeads f) (probAllTails f) :=
  Pool.failed hv h
