import QuarticSplit
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven
#print axioms Seven.Quartic.verified
#print axioms Seven.Quartic.chord
#print axioms Seven.Quartic.both
#print axioms Seven.Quartic.mf_formula
#print axioms Seven.Quartic.control
#print axioms Seven.Quartic.squeeze
#print axioms Seven.Quartic.split_fourth
#print axioms Seven.Quartic.split_bound
#print axioms Seven.Quartic.alternative
#print axioms Seven.Quartic.structured
#print axioms Seven.Quartic.two_duos
#check Seven.Quartic.alternative
#check Seven.Quartic.structured
#check Seven.Quartic.two_duos
example (p : Bias) (t : Tab) (ht : BinaryReduction.Admissible t) (h : TwoDuo p t) :
    128*(probAllHeads (BinaryReduction.bprofile p t)*probAllTails (BinaryReduction.bprofile p t)) <
        697/1000 := by
  rw [BinaryReduction.head_eq,BinaryReduction.tail_eq]
  exact Quartic.two_duos ht h
