import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts01 : List Chart := [
  ⟨⟨![0,1,2,4,3],![0,2,1,3,5,4,7,6,8,9]⟩,false,![nineMap4,nineMap4,nineMap5,nineMap1,nineMap1]⟩,
  ⟨⟨![0,1,2,4,3],![0,2,1,3,5,4,7,6,8,9]⟩,true,![nineMap6,nineMap6,nineMap7,nineMap3,nineMap3]⟩]

theorem nineCharts01_ok : nineCharts01.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
