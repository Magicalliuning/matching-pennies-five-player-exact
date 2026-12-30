import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts07 : List Chart := [
  ⟨⟨![1,0,2,4,3],![3,5,4,0,2,1,7,6,8,9]⟩,false,![nineMap4,nineMap4,nineMap18,nineMap16,nineMap16]⟩,
  ⟨⟨![1,0,2,4,3],![3,5,4,0,2,1,7,6,8,9]⟩,true,![nineMap6,nineMap6,nineMap19,nineMap17,nineMap17]⟩]

theorem nineCharts07_ok : nineCharts07.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
