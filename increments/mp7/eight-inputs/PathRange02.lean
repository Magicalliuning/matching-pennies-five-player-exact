import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape02 : Tape := fun _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange02 : Checked path 1080 1620 :=
  segment (t:=pathTape02) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
