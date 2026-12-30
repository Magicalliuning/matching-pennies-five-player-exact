import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts05 : List Chart := [
  ⟨⟨![0,1,4,3,2],![2,1,0,5,4,3,8,7,6,9]⟩,false,![nineMap14,nineMap14,nineMap5,nineMap5,nineMap5]⟩,
  ⟨⟨![0,1,4,3,2],![2,1,0,5,4,3,8,7,6,9]⟩,true,![nineMap15,nineMap15,nineMap7,nineMap7,nineMap7]⟩]

theorem nineCharts05_ok : nineCharts05.all (goodChart nine)=true := by decide

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
