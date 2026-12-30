import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def route_m497 : Route where
  edge := ![edge 1 4 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[2,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[1,4,7],168⟩, ⟨[0,2,5,6],34944⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m497_rewired : Bounded m497 :=
  routed (r:=route_m497) (by unfold legal; decide) (by unfold checked follows; decide)

def m509 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60104⟩]
def route_m509 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],234⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m509_rewired : Bounded m509 :=
  routed (r:=route_m509) (by unfold legal; decide) (by unfold checked follows; decide)

def m522 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60096⟩]
def route_m522 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],234⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m522_rewired : Bounded m522 :=
  routed (r:=route_m522) (by unfold legal; decide) (by unfold checked follows; decide)

def m524 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],61120⟩]
def route_m524 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],234⟩, ⟨[4,5,6,7],61120⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m524_rewired : Bounded m524 :=
  routed (r:=route_m524) (by unfold legal; decide) (by unfold checked follows; decide)

def m539 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],63680⟩]
def route_m539 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],234⟩, ⟨[3,5,6,7],59584⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m539_rewired : Bounded m539 :=
  routed (r:=route_m539) (by unfold legal; decide) (by unfold checked follows; decide)

def m540 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],64192⟩]
def route_m540 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],234⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m540_rewired : Bounded m540 :=
  routed (r:=route_m540) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
