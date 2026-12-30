import LabelNine

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineTags : List ℕ := [0, 1, 5, 13, 28, 29, 30, 33, 34, 40, 42, 53, 140, 146, 377, 729, 730, 731, 738, 742, 747, 748, 758, 759, 762, 765, 774, 777, 785, 792, 796, 801, 804, 981, 985, 990, 1098, 1233, 1234, 1263, 2916, 2918, 2919, 2922, 2944, 2973, 3003, 3006, 3015, 3084, 3096, 3645, 3646, 3651, 3660, 3678, 3681, 3687, 3816, 9477, 9479, 9505]
def nineAllowed : ℕ → Bool := nineTags.contains
theorem nineTags_count : nineTags.length=62 := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
