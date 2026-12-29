import SquareResult
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven.Residual
#print axioms SharedDice.Alternating.expand
#print axioms SharedDice.Alternating.remove
#print axioms Seven.SquareEdges.realize
#print axioms Seven.SquareEdges.positive_column
#print axioms Seven.SquareEdges.opposite_corner
#print axioms Seven.SquareEdges.impossible
#print axioms Seven.SquareCount.thin
#print axioms Seven.SquareCount.induced_even
#print axioms Seven.SquareCount.count
#print axioms Seven.SquareCount.forced_card
#print axioms square_extract
#print axioms square_iff
#print axioms seven_no_square_iff
#check Seven.SquareEdges.impossible
#check Seven.SquareCount.forced_card
#check seven_no_square_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ FilteredCounter j := seven_no_square_iff
