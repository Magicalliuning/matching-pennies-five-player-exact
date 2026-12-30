import LabelMenu

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def quads : List Quad := [
  ⟨0,4,1,3⟩,
  ⟨0,4,6,9⟩,
  ⟨0,5,2,3⟩,
  ⟨0,5,7,9⟩,
  ⟨0,8,1,7⟩,
  ⟨0,8,2,6⟩,
  ⟨1,3,6,9⟩,
  ⟨1,5,2,4⟩,
  ⟨1,5,8,9⟩,
  ⟨1,7,2,6⟩,
  ⟨2,3,7,9⟩,
  ⟨2,4,8,9⟩,
  ⟨3,8,4,7⟩,
  ⟨3,8,5,6⟩,
  ⟨4,7,5,6⟩]
theorem quads_ok : quads.all isSquare=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
