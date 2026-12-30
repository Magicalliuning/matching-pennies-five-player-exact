import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p186 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43144⟩]
def rp186_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],168⟩, ⟨[2,5,6],234⟩, ⟨[1,4,6,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p186_30 : Valid p186 (reduce 0 3 3 0) :=
  straightforward rp186_30 (by unfold legal; decide) (by unfold simple; decide)
def rp186_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[4,5,6,7],51200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p186_21 : Valid p186 (reduce 0 3 2 1) :=
  straightforward rp186_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p186_cells : Bounded p186 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_p186_30 ok_p186_21

def p187 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def rp187_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],168⟩, ⟨[2,5,6],234⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p187_30 : Valid p187 (reduce 0 3 3 0) :=
  straightforward rp187_30 (by unfold legal; decide) (by unfold simple; decide)
def rp187_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,5,7],168⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p187_21 : Valid p187 (reduce 0 3 2 1) :=
  straightforward rp187_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p187_cells : Bounded p187 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_p187_30 ok_p187_21

def p191 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43648⟩]
def rp191_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[1,3,4,7],43648⟩, ⟨[0,3,5,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p191_30 : Valid p191 (reduce 2 6 3 0) :=
  straightforward rp191_30 (by unfold legal; decide) (by unfold simple; decide)
def rp191_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5],14⟩, ⟨[2,3,4],234⟩, ⟨[0,3,5],168⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p191_21 : Valid p191 (reduce 2 6 2 1) :=
  straightforward rp191_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p191_cells : Bounded p191 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 6 (by decide)
    (by unfold visible; decide) ok_p191_30 ok_p191_21

def p196 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43144⟩]
def rp196_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p196_30 : Valid p196 (reduce 3 4 3 0) :=
  straightforward rp196_30 (by unfold legal; decide) (by unfold simple; decide)
def rp196_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,7],128⟩, ⟨[1,6,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p196_21 : Valid p196 (reduce 3 4 2 1) :=
  straightforward rp196_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p196_cells : Bounded p196 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p196_30 ok_p196_21

def p198 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43688⟩]
def rp198_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p198_30 : Valid p198 (reduce 3 4 3 0) :=
  straightforward rp198_30 (by unfold legal; decide) (by unfold simple; decide)
def rp198_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p198_21 : Valid p198 (reduce 3 4 2 1) :=
  straightforward rp198_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p198_cells : Bounded p198 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p198_30 ok_p198_21

def p199 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43688⟩]
def rp199_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p199_30 : Valid p199 (reduce 3 4 3 0) :=
  straightforward rp199_30 (by unfold legal; decide) (by unfold simple; decide)
def rp199_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p199_21 : Valid p199 (reduce 3 4 2 1) :=
  straightforward rp199_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p199_cells : Bounded p199 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p199_30 ok_p199_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
