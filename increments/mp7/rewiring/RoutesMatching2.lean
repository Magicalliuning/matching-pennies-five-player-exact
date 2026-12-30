import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def m233 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60040⟩]
def route_m233 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],236⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[1,2,5,7],60608⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m233_rewired : Bounded m233 :=
  routed (r:=route_m233) (by unfold legal; decide) (by unfold checked follows; decide)

def m264 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],63688⟩]
def route_m264 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[3,5,6,7],59592⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m264_rewired : Bounded m264 :=
  routed (r:=route_m264) (by unfold legal; decide) (by unfold checked follows; decide)

def m292 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],51392⟩]
def route_m292 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],236⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m292_rewired : Bounded m292 :=
  routed (r:=route_m292) (by unfold legal; decide) (by unfold checked follows; decide)

def m312 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],51336⟩]
def route_m312 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[1,2,5,7],57536⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m312_rewired : Bounded m312 :=
  routed (r:=route_m312) (by unfold legal; decide) (by unfold checked follows; decide)

def m314 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],52424⟩]
def route_m314 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],236⟩, ⟨[4,5,7],200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m314_rewired : Bounded m314 :=
  routed (r:=route_m314) (by unfold legal; decide) (by unfold checked follows; decide)

def m338 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],51392⟩]
def route_m338 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m338_rewired : Bounded m338 :=
  routed (r:=route_m338) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
