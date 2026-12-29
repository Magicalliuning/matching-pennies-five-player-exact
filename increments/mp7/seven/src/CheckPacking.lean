import PackThree
open OMA.S_matching_pennies_pairwise_shared_dice
open Seven BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
#print axioms Seven.Packing.incoming
#print axioms Seven.Packing.two_links
#print axioms Seven.Packing.meet
#print axioms Seven.Packing.finish
#print axioms Seven.Packing.no_three
#print axioms Seven.Packing.forced
#print axioms Seven.Packing.overload
#print axioms Seven.Packing.directed
#check Seven.Packing.directed
example {t : Tab} (ht : Admissible t) (p : Bias)
    (h : ∀ i, ∃ j, i ≠ j ∧ 1/8 < impact p t i j) :
    (128*(headPoly p t * tailPoly p t))^2 ≤ (161/200)*(301/500) :=
  Packing.directed ht h
example {t : Tab} (ht : Admissible t) (p : Bias)
    (h : ∀ i, ∃ j, i ≠ j ∧ 1/8 < impact p t i j) :
    (128*(probAllHeads (bprofile p t)*probAllTails (bprofile p t)))^2 ≤ (161/200)*(301/500) := by
  rw [head_eq,tail_eq]
  exact Packing.directed ht h
