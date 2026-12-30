import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape09 : Tape := fun _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange09 : Checked path 3951 4491 :=
  segment (t:=pathTape09) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
