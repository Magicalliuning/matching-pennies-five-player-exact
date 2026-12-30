import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p348 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],254⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def rp348_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],168⟩, ⟨[2,5,6],254⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p348_30 : Valid p348 (reduce 0 3 3 0) :=
  straightforward rp348_30 (by unfold legal; decide) (by unfold simple; decide)
def rp348_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,5,7],168⟩, ⟨[1,5,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p348_21 : Valid p348 (reduce 0 3 2 1) :=
  straightforward rp348_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p348_cells : Bounded p348 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_p348_30 ok_p348_21

def p354 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43648⟩]
def rp354_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[2,5,6],236⟩, ⟨[1,4,6,7],43648⟩, ⟨[1,2,4,5,7],2827526272⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p354_30 : Valid p354 (reduce 0 3 3 0) :=
  straightforward rp354_30 (by unfold legal; decide) (by unfold simple; decide)
def rp354_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,4],8⟩, ⟨[2,5,6],168⟩, ⟨[4,5,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p354_21 : Valid p354 (reduce 0 3 2 1) :=
  straightforward rp354_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p354_cells : Bounded p354 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_p354_30 ok_p354_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
