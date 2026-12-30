import LabelQuads

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def ninePerms : List Sym := [
  ⟨![0,1,2,3,4],![0,1,2,3,4,5,6,7,8,9]⟩,
  ⟨![0,1,2,4,3],![0,2,1,3,5,4,7,6,8,9]⟩,
  ⟨![0,1,3,2,4],![1,0,2,4,3,5,6,8,7,9]⟩,
  ⟨![0,1,3,4,2],![1,2,0,4,5,3,8,6,7,9]⟩,
  ⟨![0,1,4,2,3],![2,0,1,5,3,4,7,8,6,9]⟩,
  ⟨![0,1,4,3,2],![2,1,0,5,4,3,8,7,6,9]⟩,
  ⟨![1,0,2,3,4],![3,4,5,0,1,2,6,7,8,9]⟩,
  ⟨![1,0,2,4,3],![3,5,4,0,2,1,7,6,8,9]⟩,
  ⟨![1,0,3,2,4],![4,3,5,1,0,2,6,8,7,9]⟩,
  ⟨![1,0,3,4,2],![4,5,3,1,2,0,8,6,7,9]⟩,
  ⟨![1,0,4,2,3],![5,3,4,2,0,1,7,8,6,9]⟩,
  ⟨![1,0,4,3,2],![5,4,3,2,1,0,8,7,6,9]⟩]
theorem ninePerms_ok : ninePerms.all (isValid nine)=true := by decide
def nineTests : Menu nine := prepare ninePerms quads ninePerms_ok quads_ok

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
