import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m461 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64744⟩]
def rm461_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[2,5,6,7],64744⟩, ⟨[0,1,5,6,7],2862647424⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m461_30 : Valid m461 (reduce 3 4 3 0) :=
  straightforward rm461_30 (by unfold legal; decide) (by unfold simple; decide)
def rm461_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],178⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m461_21 : Valid m461 (reduce 3 4 2 1) :=
  straightforward rm461_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m461_cells : Bounded m461 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m461_30 ok_m461_21

def m462 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],65256⟩]
def rm462_3032 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[2,4],13⟩, ⟨[1,2,7],178⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3032 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm462_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm462_3031 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],7⟩, ⟨[0,6],13⟩, ⟨[2,6],13⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3031 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm462_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm462_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],178⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3030 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm462_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm462_3021 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],8⟩, ⟨[0,6],8⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3021 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm462_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm462_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3020 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm462_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm462_3010 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],4⟩, ⟨[0,6],4⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_3010 : Valid m462 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm462_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_30 : Valid m462 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m462_3032 ok_m462_3031 ok_m462_3030 ok_m462_3021 ok_m462_3020 ok_m462_3010
def rm462_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],14⟩, ⟨[6,7],14⟩, ⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m462_21 : Valid m462 (reduce 2 5 2 1) :=
  straightforward rm462_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m462_cells : Bounded m462 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m462_30 ok_m462_21

def m463 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65512⟩]
def rm463_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[0,1,7],168⟩, ⟨[2,5,6,7],65512⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m463_30 : Valid m463 (reduce 3 4 3 0) :=
  straightforward rm463_30 (by unfold legal; decide) (by unfold simple; decide)
def rm463_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],242⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m463_21 : Valid m463 (reduce 3 4 2 1) :=
  straightforward rm463_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m463_cells : Bounded m463 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m463_30 ok_m463_21

def m474 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43168⟩]
def rm474_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],128⟩, ⟨[0,1,6,7],34944⟩, ⟨[2,5,6,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m474_30 : Valid m474 (reduce 3 4 3 0) :=
  straightforward rm474_30 (by unfold legal; decide) (by unfold simple; decide)
def rm474_21 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1],2⟩, ⟨[1],2⟩, ⟨[3,5],14⟩, ⟨[0,3,6],168⟩, ⟨[0,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m474_21 : Valid m474 (reduce 3 4 2 1) :=
  straightforward rm474_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m474_cells : Bounded m474 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m474_30 ok_m474_21

def m510 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60616⟩]
def rm510_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[2,5,6,7],60616⟩, ⟨[0,1,5,6,7],2862645376⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m510_30 : Valid m510 (reduce 3 4 3 0) :=
  straightforward rm510_30 (by unfold legal; decide) (by unfold simple; decide)
def rm510_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],186⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m510_21 : Valid m510 (reduce 3 4 2 1) :=
  straightforward rm510_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m510_cells : Bounded m510 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m510_30 ok_m510_21

def m559 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59528⟩]
def rm559_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m559_30 : Valid m559 (reduce 2 5 3 0) :=
  straightforward rm559_30 (by unfold legal; decide) (by unfold simple; decide)
def rm559_21 : Route where
  edge := ![edge 0 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[1,3,4],232⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m559_21 : Valid m559 (reduce 2 5 2 1) :=
  straightforward rm559_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m559_cells : Bounded m559 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m559_30 ok_m559_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
