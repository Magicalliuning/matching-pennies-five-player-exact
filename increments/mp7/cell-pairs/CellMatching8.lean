import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m401 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60584⟩]
def rm401_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43144⟩, ⟨[2,5,6,7],60584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m401_30 : Valid m401 (reduce 1 4 3 0) :=
  straightforward rm401_30 (by unfold legal; decide) (by unfold simple; decide)
def rm401_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m401_21 : Valid m401 (reduce 1 4 2 1) :=
  straightforward rm401_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m401_cells : Bounded m401 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m401_30 ok_m401_21

def m402 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61096⟩]
def rm402_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43144⟩, ⟨[2,5,6,7],61096⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m402_30 : Valid m402 (reduce 1 4 3 0) :=
  straightforward rm402_30 (by unfold legal; decide) (by unfold simple; decide)
def rm402_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m402_21 : Valid m402 (reduce 1 4 2 1) :=
  straightforward rm402_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m402_cells : Bounded m402 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m402_30 ok_m402_21

def m414 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60648⟩]
def rm414_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[2,5,6,7],60648⟩, ⟨[0,1,5,6,7],2862647424⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m414_30 : Valid m414 (reduce 3 4 3 0) :=
  straightforward rm414_30 (by unfold legal; decide) (by unfold simple; decide)
def rm414_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],178⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m414_21 : Valid m414 (reduce 3 4 2 1) :=
  straightforward rm414_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m414_cells : Bounded m414 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m414_30 ok_m414_21

def m415 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61160⟩]
def rm415_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m415_30 : Valid m415 (reduce 2 5 3 0) :=
  straightforward rm415_30 (by unfold legal; decide) (by unfold simple; decide)
def rm415_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],14⟩, ⟨[6,7],14⟩, ⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m415_21 : Valid m415 (reduce 2 5 2 1) :=
  straightforward rm415_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m415_cells : Bounded m415 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m415_30 ok_m415_21

def m417 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59528⟩]
def rm417_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m417_30 : Valid m417 (reduce 2 5 3 0) :=
  straightforward rm417_30 (by unfold legal; decide) (by unfold simple; decide)
def rm417_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],232⟩, ⟨[0,1,3],232⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m417_21 : Valid m417 (reduce 2 5 2 1) :=
  straightforward rm417_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m417_cells : Bounded m417 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m417_30 ok_m417_21

def m418 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59560⟩]
def rm418_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],232⟩, ⟨[0,2,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m418_30 : Valid m418 (reduce 3 5 3 0) :=
  straightforward rm418_30 (by unfold legal; decide) (by unfold simple; decide)
def rm418_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],232⟩, ⟨[0,3,6],224⟩, ⟨[2,6,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m418_21 : Valid m418 (reduce 3 5 2 1) :=
  straightforward rm418_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m418_cells : Bounded m418 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 5 (by decide)
    (by unfold visible; decide) ok_m418_30 ok_m418_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
