import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m561 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60552⟩]
def rm561_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43136⟩, ⟨[2,5,6,7],60552⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m561_30 : Valid m561 (reduce 1 4 3 0) :=
  straightforward rm561_30 (by unfold legal; decide) (by unfold simple; decide)
def rm561_21 : Route where
  edge := ![edge 3 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[3,5],14⟩, ⟨[3,5],14⟩, ⟨[1,7],14⟩, ⟨[0,1,2],168⟩, ⟨[0,2,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m561_21 : Valid m561 (reduce 1 4 2 1) :=
  straightforward rm561_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m561_cells : Bounded m561 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m561_30 ok_m561_21

def m573 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59520⟩]
def rm573_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,3,6],168⟩, ⟨[2,3,6],84⟩, ⟨[1,4,7],234⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m573_30 : Valid m573 (reduce 2 5 3 0) :=
  straightforward rm573_30 (by unfold legal; decide) (by unfold simple; decide)
def rm573_21 : Route where
  edge := ![edge 0 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[1,3,4],232⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m573_21 : Valid m573 (reduce 2 5 2 1) :=
  straightforward rm573_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m573_cells : Bounded m573 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m573_30 ok_m573_21

def m575 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60544⟩]
def rm575_30 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[0,5,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m575_30 : Valid m575 (reduce 1 2 3 0) :=
  straightforward rm575_30 (by unfold legal; decide) (by unfold simple; decide)
def rm575_21 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],224⟩, ⟨[5,6,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m575_21 : Valid m575 (reduce 1 2 2 1) :=
  straightforward rm575_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m575_cells : Bounded m575 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 2 (by decide)
    (by unfold visible; decide) ok_m575_30 ok_m575_21

def m595 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65528⟩]
def rm595_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],232⟩, ⟨[3,4,6,7],60104⟩, ⟨[2,5,6,7],65528⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m595_30 : Valid m595 (reduce 0 1 3 0) :=
  straightforward rm595_30 (by unfold legal; decide) (by unfold simple; decide)
def rm595_21 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,2],8⟩, ⟨[0,2],8⟩, ⟨[3,4,5],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m595_21 : Valid m595 (reduce 0 1 2 1) :=
  straightforward rm595_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m595_cells : Bounded m595 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m595_30 ok_m595_21

def m600 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],65258⟩]
def rm600_30 : Route where
  edge := ![edge 1 4 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[2,6],11⟩, ⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,1,6],138⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m600_30 : Valid m600 (reduce 6 7 3 0) :=
  straightforward rm600_30 (by unfold legal; decide) (by unfold simple; decide)
def rm600_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[2,5],14⟩, ⟨[2,5],14⟩, ⟨[0,1,3],168⟩, ⟨[0,3,4],168⟩, ⟨[1,4,6],142⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m600_21 : Valid m600 (reduce 6 7 2 1) :=
  straightforward rm600_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m600_cells : Bounded m600 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 6 7 (by decide)
    (by unfold visible; decide) ok_m600_30 ok_m600_21

def m601 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65514⟩]
def rm601_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[0,1,7],168⟩, ⟨[2,5,6,7],65514⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m601_30 : Valid m601 (reduce 3 4 3 0) :=
  straightforward rm601_30 (by unfold legal; decide) (by unfold simple; decide)
def rm601_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],242⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m601_21 : Valid m601 (reduce 3 4 2 1) :=
  straightforward rm601_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m601_cells : Bounded m601 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m601_30 ok_m601_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
