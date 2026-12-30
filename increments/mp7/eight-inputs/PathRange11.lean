import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape11 : Tape := fun _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange11 : Checked path 5031 5571 :=
  segment (t:=pathTape11) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
