import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p200 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43688⟩]
def rp200_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],168⟩, ⟨[2,5,6],234⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p200_30 : Valid p200 (reduce 0 3 3 0) :=
  straightforward rp200_30 (by unfold legal; decide) (by unfold simple; decide)
def rp200_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,7],8⟩, ⟨[0,5,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p200_21 : Valid p200 (reduce 0 3 2 1) :=
  straightforward rp200_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p200_cells : Bounded p200 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_p200_30 ok_p200_21

def p211 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43688⟩]
def rp211_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,3],2⟩, ⟨[1,3],2⟩, ⟨[2,5,6],234⟩, ⟨[2,5,6],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p211_30 : Valid p211 (reduce 3 7 3 0) :=
  straightforward rp211_30 (by unfold legal; decide) (by unfold simple; decide)
def rp211_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,5],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],200⟩, ⟨[1,3,4,6],43682⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p211_21 : Valid p211 (reduce 3 7 2 1) :=
  straightforward rp211_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p211_cells : Bounded p211 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 7 (by decide)
    (by unfold visible; decide) ok_p211_30 ok_p211_21

def p212 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43688⟩]
def rp212_30 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,7],162⟩, ⟨[1,3,7],162⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p212_30 : Valid p212 (reduce 3 4 3 0) :=
  straightforward rp212_30 (by unfold legal; decide) (by unfold simple; decide)
def rp212_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],43648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p212_21 : Valid p212 (reduce 3 4 2 1) :=
  straightforward rp212_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p212_cells : Bounded p212 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p212_30 ok_p212_21

def p238 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43688⟩]
def rp238_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p238_30 : Valid p238 (reduce 3 4 3 0) :=
  straightforward rp238_30 (by unfold legal; decide) (by unfold simple; decide)
def rp238_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p238_21 : Valid p238 (reduce 3 4 2 1) :=
  straightforward rp238_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p238_cells : Bounded p238 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p238_30 ok_p238_21

def p243 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43144⟩]
def rp243_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,5,6,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p243_30 : Valid p243 (reduce 2 4 3 0) :=
  straightforward rp243_30 (by unfold legal; decide) (by unfold simple; decide)
def rp243_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],228⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p243_21 : Valid p243 (reduce 2 4 2 1) :=
  straightforward rp243_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p243_cells : Bounded p243 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p243_30 ok_p243_21

def p262 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43688⟩]
def rp262_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p262_30 : Valid p262 (reduce 3 4 3 0) :=
  straightforward rp262_30 (by unfold legal; decide) (by unfold simple; decide)
def rp262_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],43648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p262_21 : Valid p262 (reduce 3 4 2 1) :=
  straightforward rp262_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p262_cells : Bounded p262 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p262_30 ok_p262_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
