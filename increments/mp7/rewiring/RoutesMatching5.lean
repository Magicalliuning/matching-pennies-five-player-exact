import RewireCheck
import BundleTests

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def m556 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60074⟩]
def route_m556 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m556_rewired : Bounded m556 :=
  routed (r:=route_m556) (by unfold legal; decide) (by unfold checked follows; decide)

def m560 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60040⟩]
def route_m560 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m560_rewired : Bounded m560 :=
  routed (r:=route_m560) (by unfold legal; decide) (by unfold checked follows; decide)

def m574 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60032⟩]
def route_m574 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m574_rewired : Bounded m574 :=
  routed (r:=route_m574) (by unfold legal; decide) (by unfold checked follows; decide)

def m585 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60128⟩]
def route_m585 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],234⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m585_rewired : Bounded m585 :=
  routed (r:=route_m585) (by unfold legal; decide) (by unfold checked follows; decide)

def m589 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],43648⟩]
def route_m589 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,2,7],200⟩, ⟨[4,5,7],232⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m589_rewired : Bounded m589 :=
  routed (r:=route_m589) (by unfold legal; decide) (by unfold checked follows; decide)

def m623 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],64128⟩]
def route_m623 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
theorem m623_rewired : Bounded m623 :=
  routed (r:=route_m623) (by unfold legal; decide) (by unfold checked follows; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
