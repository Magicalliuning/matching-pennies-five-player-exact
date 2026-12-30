import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def pathTape03 : Tape := fun _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem pathRange03 : Checked path 1620 2160 :=
  segment (t:=pathTape03) (act:=pathAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
