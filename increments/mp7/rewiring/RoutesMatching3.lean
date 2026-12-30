import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def m353 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],52424⟩]
def route_m353 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],248⟩, ⟨[4,5,7],200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m353_rewired : Bounded m353 :=
  routed (r:=route_m353) (by unfold legal; decide) (by unfold checked follows; decide)

def m387 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59616⟩]
def route_m387 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m387_rewired : Bounded m387 :=
  routed (r:=route_m387) (by unfold legal; decide) (by unfold checked follows; decide)

def m419 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],43688⟩]
def route_m419 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],200⟩, ⟨[0,3,6],232⟩, ⟨[1,2,7],200⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m419_rewired : Bounded m419 :=
  routed (r:=route_m419) (by unfold legal; decide) (by unfold checked follows; decide)

def m420 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60072⟩]
def route_m420 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],232⟩, ⟨[0,3,6],232⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m420_rewired : Bounded m420 :=
  routed (r:=route_m420) (by unfold legal; decide) (by unfold checked follows; decide)

def m422 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],51336⟩]
def route_m422 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[1,2,5],224⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m422_rewired : Bounded m422 :=
  routed (r:=route_m422) (by unfold legal; decide) (by unfold checked follows; decide)

def m434 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],51328⟩]
def route_m434 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[1,2,5,7],57472⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m434_rewired : Bounded m434 :=
  routed (r:=route_m434) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
