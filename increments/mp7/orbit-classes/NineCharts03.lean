import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts03 : List Chart := [
  ⟨⟨![0,1,3,4,2],![1,2,0,4,5,3,8,6,7,9]⟩,false,![nineMap10,nineMap10,nineMap5,nineMap5,nineMap1]⟩,
  ⟨⟨![0,1,3,4,2],![1,2,0,4,5,3,8,6,7,9]⟩,true,![nineMap11,nineMap11,nineMap7,nineMap7,nineMap3]⟩]

theorem nineCharts03_ok : nineCharts03.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
