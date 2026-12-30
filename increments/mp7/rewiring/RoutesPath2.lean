import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def p55 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43144⟩]
def route_p55 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43144⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p55_rewired : Bounded p55 :=
  routed (r:=route_p55) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p144 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,3,4,7],34944⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p144_rewired : Bounded p144 :=
  routed (r:=route_p144) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p181 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,3,4],234⟩, ⟨[0,5,6,7],43648⟩, ⟨[1,5,6,7],43648⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p181_rewired : Bounded p181 :=
  routed (r:=route_p181) (by unfold legal; decide) (by unfold checked follows; decide)

def p192 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],248⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43168⟩]
def route_p192 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[3,4,6],168⟩, ⟨[2,5,6],248⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p192_rewired : Bounded p192 :=
  routed (r:=route_p192) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p206 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,3,4,7],34944⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p206_rewired : Bounded p206 :=
  routed (r:=route_p206) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p217 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,3,4],232⟩, ⟨[0,5,6,7],43136⟩, ⟨[1,5,6,7],43136⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p217_rewired : Bounded p217 :=
  routed (r:=route_p217) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
