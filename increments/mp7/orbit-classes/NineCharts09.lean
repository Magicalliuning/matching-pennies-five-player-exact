import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts09 : List Chart := [
  ⟨⟨![1,0,3,4,2],![4,5,3,1,2,0,8,6,7,9]⟩,false,![nineMap10,nineMap10,nineMap18,nineMap18,nineMap16]⟩,
  ⟨⟨![1,0,3,4,2],![4,5,3,1,2,0,8,6,7,9]⟩,true,![nineMap11,nineMap11,nineMap19,nineMap19,nineMap17]⟩]

theorem nineCharts09_ok : nineCharts09.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
