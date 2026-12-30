import MaskWitness
import NineFirst
import TenFirst
open OMA.S_matching_pennies_pairwise_shared_dice
#print axioms Bundles.Masks.read_pin
#print axioms Bundles.Masks.read_same
#print axioms Bundles.Masks.cut_sound
#print axioms Bundles.Masks.legal
#print axioms Bundles.Masks.wired
#print axioms Bundles.Masks.moved
#print axioms Bundles.Masks.move_mono
#print axioms Bundles.Masks.sound
#print axioms Bundles.Masks.mono_of_upward
#print axioms Bundles.Masks.Sample.correct
#print axioms Bundles.Masks.assembly
#print axioms Bundles.Masks.accept
#print axioms Bundles.Masks.excluded
#print axioms Bundles.Masks.can_iff
#print axioms Bundles.Masks.reuse
#print axioms Bundles.Masks.equivalent
#print axioms Bundles.Masks.nineFirst_ok
#print axioms Bundles.Masks.tenFirst_ok
#print axioms Bundles.Quotient.comparison
#print axioms Bundles.Quotient.transfer
#print axioms Bundles.Quotient.iff_same
#print axioms Bundles.Quotient.wire_iff
#print axioms Bundles.Quotient.freeze_refines
#print axioms Bundles.Quotient.glue_refines
#print axioms Bundles.Quotient.five_children
#print axioms Seven.DenseFive.project_data
#print axioms Seven.DenseFive.extract
#print axioms Seven.DenseFive.blocked_after
#print axioms Seven.DenseFive.deny
#print axioms Seven.DenseFive.frame_nine
#print axioms Seven.DenseFive.frame_ten
#print axioms Seven.DenseFive.minimal
#print axioms Seven.DenseFive.cannot
#print axioms Seven.DenseFive.no_cover
#print axioms Seven.DenseFive.paired
#print axioms Seven.DenseFive.remaining
#print axioms Seven.DenseFive.remainder
#print axioms Seven.Residual.mask_iff
#print axioms Seven.Residual.seven_mask_iff
#check Bundles.Masks.sound
#check Bundles.Quotient.five_children
#check Seven.DenseFive.no_cover
#check Seven.DenseFive.remainder
#check Seven.Residual.mask_iff
#check Seven.Residual.seven_mask_iff
example : IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
    ¬∃ j ∈ Set.Ioo (0:ℝ) 1, Seven.rootEq j ∧ Seven.Residual.MaskCounter j :=
  Seven.Residual.seven_mask_iff
set_option maxRecDepth 4000 in
example : Bundles.Masks.nineFirst.length=200 ∧ Bundles.Masks.tenFirst.length=200 := by
  decide
