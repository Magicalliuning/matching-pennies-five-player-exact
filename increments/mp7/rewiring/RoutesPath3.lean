import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def p234 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43136⟩]
def route_p234 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,5,6,7],43136⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p234_rewired : Bounded p234 :=
  routed (r:=route_p234) (by unfold legal; decide) (by unfold checked follows; decide)

def p242 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43144⟩]
def route_p242 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,5,6,7],43144⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p242_rewired : Bounded p242 :=
  routed (r:=route_p242) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p266 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],236⟩, ⟨[2,5,6],236⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,3,4,7],34944⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p266_rewired : Bounded p266 :=
  routed (r:=route_p266) (by unfold legal; decide) (by unfold checked follows; decide)

def p290 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],248⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43168⟩]
def route_p290 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,3,5],236⟩, ⟨[1,4,6,7],43168⟩, ⟨[0,5,6,7],43168⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p290_rewired : Bounded p290 :=
  routed (r:=route_p290) (by unfold legal; decide) (by unfold checked follows; decide)

def p361 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],248⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def route_p361 : Route where
  edge := ![edge 0 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[1,3,4],168⟩, ⟨[2,3,4],236⟩, ⟨[0,5,6],168⟩, ⟨[2,5,6],248⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p361_rewired : Bounded p361 :=
  routed (r:=route_p361) (by unfold legal; decide) (by unfold checked follows; decide)

def route_p398 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],254⟩, ⟨[3,4,5,6],64200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p398_rewired : Bounded p398 :=
  routed (r:=route_p398) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
