import LabelTen

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def tenTags : List ℕ := [0, 1, 4, 5, 14, 30, 31, 33, 34, 39, 42, 43, 51, 52, 116, 118, 127, 128, 146, 149, 733, 751, 846, 855, 857, 1011, 1023, 2944, 2947, 3034]
def tenAllowed : ℕ → Bool := tenTags.contains
theorem tenTags_count : tenTags.length=30 := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
