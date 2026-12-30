import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m155 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60584⟩]
def rm155_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,5,6,7],60584⟩, ⟨[2,3,4,6,7],4039155840⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m155_30 : Valid m155 (reduce 0 1 3 0) :=
  straightforward rm155_30 (by unfold legal; decide) (by unfold simple; decide)
def rm155_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[4,7],8⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m155_21 : Valid m155 (reduce 0 1 2 1) :=
  straightforward rm155_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m155_cells : Bounded m155 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m155_30 ok_m155_21

def m158 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],224⟩, ⟨[1,4,7],224⟩, ⟨[2,5,6,7],32768⟩]
def r0m158_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,2],4⟩, ⟨[0,7],4⟩, ⟨[3,4,5],224⟩, ⟨[3,4,6],224⟩, ⟨[2,5,6,7],32768⟩]
def r1m158_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 1 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],4⟩, ⟨[0,6],4⟩, ⟨[3,4,5],224⟩, ⟨[3,4,7],224⟩, ⟨[2,5,6,7],32768⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m158_30 : Valid m158 (reduce 0 1 3 0) :=
  ordered 7 6 r0m158_30 r1m158_30
    (by unfold legal; decide) (by unfold permitted monotest; decide)
    (by unfold legal; decide) (by unfold permitted monotest; decide)
def rm158_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[6,7],8⟩, ⟨[6,7],8⟩, ⟨[3,4,5],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m158_21 : Valid m158 (reduce 0 1 2 1) :=
  straightforward rm158_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m158_cells : Bounded m158 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m158_30 ok_m158_21

def m168 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59520⟩]
def rm168_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,3,6],168⟩, ⟨[2,3,6],84⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m168_30 : Valid m168 (reduce 2 5 3 0) :=
  straightforward rm168_30 (by unfold legal; decide) (by unfold simple; decide)
def rm168_21 : Route where
  edge := ![edge 0 2 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[2,3,4],212⟩, ⟨[1,4,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m168_21 : Valid m168 (reduce 2 5 2 1) :=
  straightforward rm168_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m168_cells : Bounded m168 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m168_30 ok_m168_21

def m169 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60544⟩]
def rm169_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43136⟩, ⟨[2,5,6,7],60544⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m169_30 : Valid m169 (reduce 1 4 3 0) :=
  straightforward rm169_30 (by unfold legal; decide) (by unfold simple; decide)
def rm169_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m169_21 : Valid m169 (reduce 1 4 2 1) :=
  straightforward rm169_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m169_cells : Bounded m169 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m169_30 ok_m169_21

def m176 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60608⟩]
def rm176_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[0,5,6,7],43136⟩, ⟨[2,5,6,7],60608⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m176_30 : Valid m176 (reduce 3 4 3 0) :=
  straightforward rm176_30 (by unfold legal; decide) (by unfold simple; decide)
def rm176_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],178⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m176_21 : Valid m176 (reduce 3 4 2 1) :=
  straightforward rm176_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m176_cells : Bounded m176 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m176_30 ok_m176_21

def m177 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61120⟩]
def rm177_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,3,6],168⟩, ⟨[2,3,6],84⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_30 : Valid m177 (reduce 2 5 3 0) :=
  straightforward rm177_30 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2132 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,4],14⟩, ⟨[2,7],14⟩, ⟨[4,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2132 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 3 2) :=
  straightforward rm177_2132 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2131 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[7],2⟩, ⟨[7],2⟩, ⟨[2,4],4⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2131 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 3 1) :=
  straightforward rm177_2131 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2130 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],138⟩, ⟨[0,1,7],168⟩, ⟨[2,6,7],216⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2130 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 3 0) :=
  straightforward rm177_2130 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2121 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2],1⟩, ⟨[2],1⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2121 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 2 1) :=
  straightforward rm177_2121 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2120 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,4],13⟩, ⟨[2,4],13⟩, ⟨[6,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2120 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 2 0) :=
  straightforward rm177_2120 (by unfold legal; decide) (by unfold simple; decide)
def rm177_2110 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,4],8⟩, ⟨[1,4],8⟩, ⟨[2,6],8⟩, ⟨[2,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_2110 : Valid m177 ((reduce 2 5 2 1) ∘ reduce 2 3 1 0) :=
  straightforward rm177_2110 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m177_21 : Valid m177 (reduce 2 5 2 1) :=
  subcases 2 3 (by decide) ok_m177_2132 ok_m177_2131 ok_m177_2130 ok_m177_2121 ok_m177_2120 ok_m177_2110
theorem m177_cells : Bounded m177 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m177_30 ok_m177_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
