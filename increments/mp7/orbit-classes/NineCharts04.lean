import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts04 : List Chart := [
  ⟨⟨![0,1,4,2,3],![2,0,1,5,3,4,7,8,6,9]⟩,false,![nineMap12,nineMap12,nineMap1,nineMap5,nineMap5]⟩,
  ⟨⟨![0,1,4,2,3],![2,0,1,5,3,4,7,8,6,9]⟩,true,![nineMap13,nineMap13,nineMap3,nineMap7,nineMap7]⟩]

theorem nineCharts04_ok : nineCharts04.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
