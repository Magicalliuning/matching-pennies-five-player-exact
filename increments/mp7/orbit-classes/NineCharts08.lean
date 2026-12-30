import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts08 : List Chart := [
  ⟨⟨![1,0,3,2,4],![4,3,5,1,0,2,6,8,7,9]⟩,false,![nineMap8,nineMap8,nineMap16,nineMap16,nineMap18]⟩,
  ⟨⟨![1,0,3,2,4],![4,3,5,1,0,2,6,8,7,9]⟩,true,![nineMap9,nineMap9,nineMap17,nineMap17,nineMap19]⟩]

theorem nineCharts08_ok : nineCharts08.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
