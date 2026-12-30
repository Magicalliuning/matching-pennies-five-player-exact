import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p263 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def rp263_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p263_30 : Valid p263 (reduce 3 4 3 0) :=
  straightforward rp263_30 (by unfold legal; decide) (by unfold simple; decide)
def rp263_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,3,6,7],43682⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p263_21 : Valid p263 (reduce 3 4 2 1) :=
  straightforward rp263_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p263_cells : Bounded p263 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p263_30 ok_p263_21

def p269 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43136⟩]
def rp269_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,5,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p269_30 : Valid p269 (reduce 2 4 3 0) :=
  straightforward rp269_30 (by unfold legal; decide) (by unfold simple; decide)
def rp269_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],228⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p269_21 : Valid p269 (reduce 2 4 2 1) :=
  straightforward rp269_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p269_cells : Bounded p269 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p269_30 ok_p269_21

def p289 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,4,6,7],43008⟩]
def rp289_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,5,6,7],43008⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p289_30 : Valid p289 (reduce 2 4 3 0) :=
  straightforward rp289_30 (by unfold legal; decide) (by unfold simple; decide)
def rp289_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],228⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p289_21 : Valid p289 (reduce 2 4 2 1) :=
  straightforward rp289_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p289_cells : Bounded p289 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p289_30 ok_p289_21

def p291 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43648⟩]
def rp291_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[1,5,7],168⟩, ⟨[0,3,5,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p291_30 : Valid p291 (reduce 2 4 3 0) :=
  straightforward rp291_30 (by unfold legal; decide) (by unfold simple; decide)
def rp291_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],236⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p291_21 : Valid p291 (reduce 2 4 2 1) :=
  straightforward rp291_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p291_cells : Bounded p291 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p291_30 ok_p291_21

def p305 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43144⟩]
def rp305_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],236⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p305_30 : Valid p305 (reduce 3 4 3 0) :=
  straightforward rp305_30 (by unfold legal; decide) (by unfold simple; decide)
def rp305_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,5,7],168⟩, ⟨[1,3,6,7],41506⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p305_21 : Valid p305 (reduce 3 4 2 1) :=
  straightforward rp305_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p305_cells : Bounded p305 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p305_30 ok_p305_21

def p317 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43136⟩]
def rp317_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],236⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p317_30 : Valid p317 (reduce 3 4 3 0) :=
  straightforward rp317_30 (by unfold legal; decide) (by unfold simple; decide)
def rp317_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,5,7],168⟩, ⟨[1,3,6,7],41504⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p317_21 : Valid p317 (reduce 3 4 2 1) :=
  straightforward rp317_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p317_cells : Bounded p317 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p317_30 ok_p317_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
