import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def p80 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43688⟩]
def rp80_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,3],2⟩, ⟨[1,3],2⟩, ⟨[2,5,6],168⟩, ⟨[2,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p80_30 : Valid p80 (reduce 3 7 3 0) :=
  straightforward rp80_30 (by unfold legal; decide) (by unfold simple; decide)
def rp80_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,5],8⟩, ⟨[2,5],8⟩, ⟨[2,3,4],168⟩, ⟨[1,4,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p80_21 : Valid p80 (reduce 3 7 2 1) :=
  straightforward rp80_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p80_cells : Bounded p80 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 7 (by decide)
    (by unfold visible; decide) ok_p80_30 ok_p80_21

def p107 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43688⟩]
def rp107_30 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[2,5,6],168⟩, ⟨[0,2,3,7],34944⟩, ⟨[0,3,5,7],43648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p107_30 : Valid p107 (reduce 1 4 3 0) :=
  straightforward rp107_30 (by unfold legal; decide) (by unfold simple; decide)
def rp107_21 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3],8⟩, ⟨[2,5,6],168⟩, ⟨[1,6,7],168⟩, ⟨[0,3,5,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p107_21 : Valid p107 (reduce 1 4 2 1) :=
  straightforward rp107_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p107_cells : Bounded p107 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_p107_30 ok_p107_21

def p111 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43136⟩]
def rp111_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p111_30 : Valid p111 (reduce 3 4 3 0) :=
  straightforward rp111_30 (by unfold legal; decide) (by unfold simple; decide)
def rp111_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3],8⟩, ⟨[2,6],8⟩, ⟨[0,3,7],128⟩, ⟨[1,6,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p111_21 : Valid p111 (reduce 3 4 2 1) :=
  straightforward rp111_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p111_cells : Bounded p111 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p111_30 ok_p111_21

def p123 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43144⟩]
def rp123_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p123_30 : Valid p123 (reduce 3 4 3 0) :=
  straightforward rp123_30 (by unfold legal; decide) (by unfold simple; decide)
def rp123_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3],8⟩, ⟨[2,6],8⟩, ⟨[0,3,7],128⟩, ⟨[1,6,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p123_21 : Valid p123 (reduce 3 4 2 1) :=
  straightforward rp123_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p123_cells : Bounded p123 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p123_30 ok_p123_21

def p146 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,4,6,7],43008⟩]
def rp146_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p146_30 : Valid p146 (reduce 3 4 3 0) :=
  straightforward rp146_30 (by unfold legal; decide) (by unfold simple; decide)
def rp146_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p146_21 : Valid p146 (reduce 3 4 2 1) :=
  straightforward rp146_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p146_cells : Bounded p146 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p146_30 ok_p146_21

def p148 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43136⟩]
def rp148_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,5,6],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p148_30 : Valid p148 (reduce 3 4 3 0) :=
  straightforward rp148_30 (by unfold legal; decide) (by unfold simple; decide)
def rp148_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2],2⟩, ⟨[2],2⟩, ⟨[0,1],8⟩, ⟨[0,3,5,7],43008⟩, ⟨[1,3,6,7],41472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_p148_21 : Valid p148 (reduce 3 4 2 1) :=
  straightforward rp148_21 (by unfold legal; decide) (by unfold simple; decide)
theorem p148_cells : Bounded p148 :=
  two_cells ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_p148_30 ok_p148_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
