import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p172 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43648⟩]
def rp172_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,5,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p172_30 : Valid p172 (reduce 2 4 3 0) :=
  straightforward rp172_30 (by unfold legal; decide) (by unfold simple; decide)
def rp172_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p172_21 : Valid p172 (reduce 2 4 2 1) :=
  straightforward rp172_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p172_cells : Bounded p172 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p172_30 ok_p172_21

def p179 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43136⟩]
def rp179_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p179_30 : Valid p179 (reduce 3 4 3 0) :=
  straightforward rp179_30 (by unfold legal; decide) (by unfold simple; decide)
def rp179_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,7],128⟩, ⟨[1,6,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p179_21 : Valid p179 (reduce 3 4 2 1) :=
  straightforward rp179_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p179_cells : Bounded p179 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p179_30 ok_p179_21

def p180 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43648⟩]
def rp180_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,5,6,7],43648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p180_30 : Valid p180 (reduce 2 4 3 0) :=
  straightforward rp180_30 (by unfold legal; decide) (by unfold simple; decide)
def rp180_21 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3],14⟩, ⟨[2,5,6],234⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p180_21 : Valid p180 (reduce 2 4 2 1) :=
  straightforward rp180_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p180_cells : Bounded p180 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 4 (by decide)
    (by unfold visible; decide) ok_p180_30 ok_p180_21

def p182 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43648⟩]
def rp182_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p182_30 : Valid p182 (reduce 3 4 3 0) :=
  straightforward rp182_30 (by unfold legal; decide) (by unfold simple; decide)
def rp182_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,7],8⟩, ⟨[0,3,5,7],43008⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p182_21 : Valid p182 (reduce 3 4 2 1) :=
  straightforward rp182_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p182_cells : Bounded p182 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p182_30 ok_p182_21

def p183 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43168⟩]
def rp183_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3],11⟩, ⟨[2,5,6],234⟩, ⟨[3,5,6],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p183_30 : Valid p183 (reduce 3 4 3 0) :=
  straightforward rp183_30 (by unfold legal; decide) (by unfold simple; decide)
def rp183_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,3,6,7],41600⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p183_21 : Valid p183 (reduce 3 4 2 1) :=
  straightforward rp183_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p183_cells : Bounded p183 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p183_30 ok_p183_21

def p184 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43144⟩]
def rp184_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3],11⟩, ⟨[2,5,6],234⟩, ⟨[3,5,6],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p184_30 : Valid p184 (reduce 3 4 3 0) :=
  straightforward rp184_30 (by unfold legal; decide) (by unfold simple; decide)
def rp184_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p184_21 : Valid p184 (reduce 3 4 2 1) :=
  straightforward rp184_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p184_cells : Bounded p184 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p184_30 ok_p184_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
