import NineWitness
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven BinaryReduction BinaryReduction.Rigidity
#print axioms SevenEdge5.five_liveIn_ge_eight
#print axioms SevenEdge5.seven_five_pair_window_eight
#print axioms Seven.Least.core_cases
#print axioms Seven.NineCore.split_live
#print axioms Seven.NineCore.isolated_pay
#print axioms Seven.NineCore.branch
#print axioms Seven.NineCore.nine
#print axioms Seven.NineCore.equality
#print axioms Seven.Residual.nine_iff
#print axioms Seven.Residual.seven_nine_iff
#check Seven.NineCore.branch
#check Seven.NineCore.equality
#check Seven.Residual.nine_iff
#check Seven.Residual.seven_nine_iff
example {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬ IsGreatest (groupPairsValues ((7-3)/2)) (value 7)) :
    9 ≤ (live p).card := (NineCore.nine ht hn).2
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ Residual.NineCounter j :=
  Residual.seven_nine_iff
