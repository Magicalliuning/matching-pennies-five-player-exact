import RouteAct

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile

def matchingTape37 : Tape := fun _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem matchingRange37 : Checked matching 5778 6318 :=
  segment (t:=matchingTape37) (act:=matchingAction) (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
