import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def m38 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],224⟩, ⟨[2,5,6,7],51200⟩]
def route_m38 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],224⟩, ⟨[3,5,6,7],51200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m38_rewired : Bounded m38 :=
  routed (r:=route_m38) (by unfold legal; decide) (by unfold checked follows; decide)

def m108 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],51392⟩]
def route_m108 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m108_rewired : Bounded m108 :=
  routed (r:=route_m108) (by unfold legal; decide) (by unfold checked follows; decide)

def m124 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],51336⟩]
def route_m124 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],57472⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m124_rewired : Bounded m124 :=
  routed (r:=route_m124) (by unfold legal; decide) (by unfold checked follows; decide)

def m126 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],52424⟩]
def route_m126 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],200⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m126_rewired : Bounded m126 :=
  routed (r:=route_m126) (by unfold legal; decide) (by unfold checked follows; decide)

def m212 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60640⟩]
def route_m212 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[4,5,7],234⟩, ⟨[2,3,5,6],64192⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m212_rewired : Bounded m212 :=
  routed (r:=route_m212) (by unfold legal; decide) (by unfold checked follows; decide)

def m222 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60040⟩]
def route_m222 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],60544⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m222_rewired : Bounded m222 :=
  routed (r:=route_m222) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
