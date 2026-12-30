import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts10 : List Chart := [
  ⟨⟨![1,0,4,2,3],![5,3,4,2,0,1,7,8,6,9]⟩,false,![nineMap12,nineMap12,nineMap16,nineMap18,nineMap18]⟩,
  ⟨⟨![1,0,4,2,3],![5,3,4,2,0,1,7,8,6,9]⟩,true,![nineMap13,nineMap13,nineMap17,nineMap19,nineMap19]⟩]

theorem nineCharts10_ok : nineCharts10.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
