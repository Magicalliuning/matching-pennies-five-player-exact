import NineMap

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)
set_option maxRecDepth 11000
set_option maxHeartbeats 10000000

def nineCharts00 : List Chart := [
  ⟨⟨![0,1,2,3,4],![0,1,2,3,4,5,6,7,8,9]⟩,false,![nineMap0,nineMap0,nineMap1,nineMap1,nineMap1]⟩,
  ⟨⟨![0,1,2,3,4],![0,1,2,3,4,5,6,7,8,9]⟩,true,![nineMap2,nineMap2,nineMap3,nineMap3,nineMap3]⟩]

theorem nineCharts00_ok : nineCharts00.all (goodChart nine)=true := by decide
def nineDefault : Chart := ⟨⟨![0,1,2,3,4],![0,1,2,3,4,5,6,7,8,9]⟩,false,![nineMap0,nineMap0,nineMap1,nineMap1,nineMap1]⟩
theorem nineDefault_ok : goodChart nine nineDefault=true := by
  exact List.all_eq_true.mp nineCharts00_ok _ (List.mem_cons_self)

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
