import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def m647 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60072⟩]
def route_m647 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m647_rewired : Bounded m647 :=
  routed (r:=route_m647) (by unfold legal; decide) (by unfold checked follows; decide)

def m663 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60064⟩]
def route_m663 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m663_rewired : Bounded m663 :=
  routed (r:=route_m663) (by unfold legal; decide) (by unfold checked follows; decide)

def m703 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],34944⟩]
def route_m703 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],224⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],232⟩, ⟨[1,2,7],200⟩, ⟨[4,5,7],200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m703_rewired : Bounded m703 :=
  routed (r:=route_m703) (by unfold legal; decide) (by unfold checked follows; decide)

def m712 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],248⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],43144⟩]
def route_m712 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],224⟩, ⟨[0,3,6],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m712_rewired : Bounded m712 :=
  routed (r:=route_m712) (by unfold legal; decide) (by unfold checked follows; decide)

def m739 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],224⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],41088⟩]
def route_m739 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],224⟩, ⟨[1,2,7],200⟩, ⟨[4,5,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m739_rewired : Bounded m739 :=
  routed (r:=route_m739) (by unfold legal; decide) (by unfold checked follows; decide)

def m744 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65262⟩]
def route_m744 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,2,4],224⟩, ⟨[0,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65262⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m744_rewired : Bounded m744 :=
  routed (r:=route_m744) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
