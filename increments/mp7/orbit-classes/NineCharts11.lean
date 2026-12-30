import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts11 : List Chart := [
  ⟨⟨![1,0,4,3,2],![5,4,3,2,1,0,8,7,6,9]⟩,false,![nineMap14,nineMap14,nineMap18,nineMap18,nineMap18]⟩,
  ⟨⟨![1,0,4,3,2],![5,4,3,2,1,0,8,7,6,9]⟩,true,![nineMap15,nineMap15,nineMap19,nineMap19,nineMap19]⟩]

theorem nineCharts11_ok : nineCharts11.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
