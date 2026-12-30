import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts06 : List Chart := [
  ⟨⟨![1,0,2,3,4],![3,4,5,0,1,2,6,7,8,9]⟩,false,![nineMap0,nineMap0,nineMap16,nineMap16,nineMap16]⟩,
  ⟨⟨![1,0,2,3,4],![3,4,5,0,1,2,6,7,8,9]⟩,true,![nineMap2,nineMap2,nineMap17,nineMap17,nineMap17]⟩]

theorem nineCharts06_ok : nineCharts06.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
