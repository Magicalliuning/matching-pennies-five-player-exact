import OddPack
open OMA.S_matching_pennies_pairwise_shared_dice.OddLinks
#print axioms Paired.peel
#print axioms Longest.no_swap
#print axioms Longest.same
#print axioms Longest.cover
#print axioms Longest.obstruct
#print axioms packing
#check packing
example {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop)
    (hodd : Odd (Fintype.card α)) (ht : ∀ i, ∃ j, i≠j ∧ R i j) :
    Star R ∨ Double R ∨ Cover R := packing hodd ht
