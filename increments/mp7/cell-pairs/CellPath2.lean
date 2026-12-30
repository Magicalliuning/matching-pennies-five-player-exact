import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p156 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43168⟩]
def rp156_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p156_30 : Valid p156 (reduce 3 4 3 0) :=
  straightforward rp156_30 (by unfold legal; decide) (by unfold simple; decide)
def rp156_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,3,6,7],41600⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p156_21 : Valid p156 (reduce 3 4 2 1) :=
  straightforward rp156_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p156_cells : Bounded p156 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p156_30 ok_p156_21

def p158 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43144⟩]
def rp158_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p158_30 : Valid p158 (reduce 3 4 3 0) :=
  straightforward rp158_30 (by unfold legal; decide) (by unfold simple; decide)
def rp158_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p158_21 : Valid p158 (reduce 3 4 2 1) :=
  straightforward rp158_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p158_cells : Bounded p158 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p158_30 ok_p158_21

def p164 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43144⟩]
def rp164_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p164_30 : Valid p164 (reduce 3 4 3 0) :=
  straightforward rp164_30 (by unfold legal; decide) (by unfold simple; decide)
def rp164_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p164_21 : Valid p164 (reduce 3 4 2 1) :=
  straightforward rp164_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p164_cells : Bounded p164 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p164_30 ok_p164_21

def p165 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43688⟩]
def rp165_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p165_30 : Valid p165 (reduce 3 4 3 0) :=
  straightforward rp165_30 (by unfold legal; decide) (by unfold simple; decide)
def rp165_21 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3],8⟩, ⟨[2,5,6],168⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p165_21 : Valid p165 (reduce 3 4 2 1) :=
  straightforward rp165_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p165_cells : Bounded p165 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p165_30 ok_p165_21

def p170 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,4,6,7],43008⟩]
def rp170_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3],11⟩, ⟨[2,5,6],234⟩, ⟨[3,5,6],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p170_30 : Valid p170 (reduce 3 4 3 0) :=
  straightforward rp170_30 (by unfold legal; decide) (by unfold simple; decide)
def rp170_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p170_21 : Valid p170 (reduce 3 4 2 1) :=
  straightforward rp170_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p170_cells : Bounded p170 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p170_30 ok_p170_21

def p171 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43136⟩]
def rp171_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3],11⟩, ⟨[2,5,6],234⟩, ⟨[3,5,6],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p171_30 : Valid p171 (reduce 3 4 3 0) :=
  straightforward rp171_30 (by unfold legal; decide) (by unfold simple; decide)
def rp171_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p171_21 : Valid p171 (reduce 3 4 2 1) :=
  straightforward rp171_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p171_cells : Bounded p171 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p171_30 ok_p171_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
