import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def p13 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,4,6,7],43008⟩]
def route_p13 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,4,6,7],43008⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p13_rewired : Bounded p13 :=
  routed (r:=route_p13) (by unfold legal; decide) (by unfold checked follows; decide)

def p20 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43136⟩]
def route_p20 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43136⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p20_rewired : Bounded p20 :=
  routed (r:=route_p20) (by unfold legal; decide) (by unfold checked follows; decide)

def p24 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],224⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],41088⟩]
def route_p24 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],224⟩, ⟨[0,3,4,7],34944⟩, ⟨[1,5,6,7],41088⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p24_rewired : Bounded p24 :=
  routed (r:=route_p24) (by unfold legal; decide) (by unfold checked follows; decide)

def p33 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43144⟩]
def route_p33 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43144⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p33_rewired : Bounded p33 :=
  routed (r:=route_p33) (by unfold legal; decide) (by unfold checked follows; decide)

def p43 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],200⟩, ⟨[0,3,5,7],32768⟩, ⟨[1,4,6,7],43008⟩]
def route_p43 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],200⟩, ⟨[3,4,5,6],41088⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p43_rewired : Bounded p43 :=
  routed (r:=route_p43) (by unfold legal; decide) (by unfold checked follows; decide)

def p46 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43168⟩]
def route_p46 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43168⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem p46_rewired : Bounded p46 :=
  routed (r:=route_p46) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
