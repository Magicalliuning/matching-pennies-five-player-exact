import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts02 : List Chart := [
  ⟨⟨![0,1,3,2,4],![1,0,2,4,3,5,6,8,7,9]⟩,false,![nineMap8,nineMap8,nineMap1,nineMap1,nineMap5]⟩,
  ⟨⟨![0,1,3,2,4],![1,0,2,4,3,5,6,8,7,9]⟩,true,![nineMap9,nineMap9,nineMap3,nineMap3,nineMap7]⟩]

theorem nineCharts02_ok : nineCharts02.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
