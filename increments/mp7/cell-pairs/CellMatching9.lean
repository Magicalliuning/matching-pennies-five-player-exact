import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m421 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60104⟩]
def rm421_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_30 : Valid m421 (reduce 2 5 3 0) :=
  straightforward rm421_30 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2132 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],14⟩, ⟨[0,3],14⟩, ⟨[1,3],14⟩, ⟨[2,7],14⟩, ⟨[2,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2132 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 3 2) :=
  straightforward rm421_2132 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2131 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1],14⟩, ⟨[0,1],14⟩, ⟨[3,4],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2131 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 3 1) :=
  straightforward rm421_2131 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2130 : Route where
  edge := ![edge 0 4 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[2,7],4⟩, ⟨[2,7],4⟩, ⟨[0,1,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2130 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 3 0) :=
  straightforward rm421_2130 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2121 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[1,7],14⟩, ⟨[1,7],14⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2121 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 2 1) :=
  straightforward rm421_2121 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2120 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[3,4],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2120 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 2 0) :=
  straightforward rm421_2120 (by unfold legal; decide) (by unfold simple; decide)
def rm421_2110 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,2],2⟩, ⟨[3,4],8⟩, ⟨[3,7],8⟩, ⟨[4,7],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_2110 : Valid m421 ((reduce 2 5 2 1) ∘ reduce 2 6 1 0) :=
  straightforward rm421_2110 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m421_21 : Valid m421 (reduce 2 5 2 1) :=
  subcases 2 6 (by decide) ok_m421_2132 ok_m421_2131 ok_m421_2130 ok_m421_2121 ok_m421_2120 ok_m421_2110
theorem m421_cells : Bounded m421 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m421_30 ok_m421_21

def m424 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],248⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65516⟩]
def rm424_30 : Route where
  edge := ![edge 2 3 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2,7],13⟩, ⟨[1,2,4],179⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m424_30 : Valid m424 (reduce 2 5 3 0) :=
  straightforward rm424_30 (by unfold legal; decide) (by unfold simple; decide)
def rm424_21 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,3,4],213⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],253⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m424_21 : Valid m424 (reduce 2 5 2 1) :=
  straightforward rm424_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m424_cells : Bounded m424 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m424_30 ok_m424_21

def m451 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],63656⟩]
def rm451_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m451_30 : Valid m451 (reduce 3 5 3 0) :=
  straightforward rm451_30 (by unfold legal; decide) (by unfold simple; decide)
def rm451_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[2,6,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m451_21 : Valid m451 (reduce 3 5 2 1) :=
  straightforward rm451_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m451_cells : Bounded m451 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 5 (by decide)
    (by unfold visible; decide) ok_m451_30 ok_m451_21

def m452 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64680⟩]
def rm452_30 : Route where
  edge := ![edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6,7],64680⟩, ⟨[0,2,3,5,7],2862647424⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m452_30 : Valid m452 (reduce 1 4 3 0) :=
  straightforward rm452_30 (by unfold legal; decide) (by unfold simple; decide)
def rm452_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m452_21 : Valid m452 (reduce 1 4 2 1) :=
  straightforward rm452_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m452_cells : Bounded m452 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m452_30 ok_m452_21

def m453 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65448⟩]
def rm453_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],232⟩, ⟨[2,5,6,7],65448⟩, ⟨[2,3,4,6,7],4241268864⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m453_30 : Valid m453 (reduce 0 1 3 0) :=
  straightforward rm453_30 (by unfold legal; decide) (by unfold simple; decide)
def rm453_21 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,2],8⟩, ⟨[0,2],8⟩, ⟨[3,4,5],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m453_21 : Valid m453 (reduce 0 1 2 1) :=
  straightforward rm453_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m453_cells : Bounded m453 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m453_30 ok_m453_21

def m460 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65256⟩]
def rm460_3032 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[4],2⟩, ⟨[4],2⟩, ⟨[2,6,7],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3032 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm460_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm460_3031 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],7⟩, ⟨[0,6],13⟩, ⟨[2,6],13⟩, ⟨[1,4,7],200⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3031 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm460_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm460_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],176⟩, ⟨[1,4,7],200⟩, ⟨[2,6,7],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3030 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm460_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm460_3021 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],8⟩, ⟨[0,6],8⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3021 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm460_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm460_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3020 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm460_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm460_3010 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],4⟩, ⟨[0,6],4⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_3010 : Valid m460 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm460_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_30 : Valid m460 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m460_3032 ok_m460_3031 ok_m460_3030 ok_m460_3021 ok_m460_3020 ok_m460_3010
def rm460_21 : Route where
  edge := ![edge 0 3 (by decide), edge 3 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,4],8⟩, ⟨[6,7],14⟩, ⟨[6,7],14⟩, ⟨[0,1,2],168⟩, ⟨[1,3,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m460_21 : Valid m460 (reduce 2 5 2 1) :=
  straightforward rm460_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m460_cells : Bounded m460 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m460_30 ok_m460_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
