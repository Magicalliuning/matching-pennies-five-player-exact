import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m633 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43688⟩]
def rm633_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[2,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m633_30 : Valid m633 (reduce 1 4 3 0) :=
  straightforward rm633_30 (by unfold legal; decide) (by unfold simple; decide)
def rm633_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[1,7],8⟩, ⟨[2,7],8⟩, ⟨[0,1,2],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m633_21 : Valid m633 (reduce 1 4 2 1) :=
  straightforward rm633_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m633_cells : Bounded m633 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m633_30 ok_m633_21

def m646 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59560⟩]
def rm646_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],234⟩, ⟨[1,2,5,6],60608⟩, ⟨[2,5,6,7],59560⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m646_30 : Valid m646 (reduce 0 3 3 0) :=
  straightforward rm646_30 (by unfold legal; decide) (by unfold simple; decide)
def rm646_21 : Route where
  edge := ![edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[4,5],8⟩, ⟨[4,5],8⟩, ⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[1,2,6],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m646_21 : Valid m646 (reduce 0 3 2 1) :=
  straightforward rm646_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m646_cells : Bounded m646 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m646_30 ok_m646_21

def m648 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60584⟩]
def rm648_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],234⟩, ⟨[1,2,5,6],60640⟩, ⟨[2,5,6,7],60584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m648_30 : Valid m648 (reduce 0 3 3 0) :=
  straightforward rm648_30 (by unfold legal; decide) (by unfold simple; decide)
def rm648_21 : Route where
  edge := ![edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[4,5],8⟩, ⟨[4,5],8⟩, ⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[1,2,6],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m648_21 : Valid m648 (reduce 0 3 2 1) :=
  straightforward rm648_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m648_cells : Bounded m648 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m648_30 ok_m648_21

def m662 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59552⟩]
def rm662_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59552⟩, ⟨[1,2,4,5,6],3938502656⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m662_30 : Valid m662 (reduce 0 3 3 0) :=
  straightforward rm662_30 (by unfold legal; decide) (by unfold simple; decide)
def rm662_21 : Route where
  edge := ![edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[4,5],8⟩, ⟨[4,5],8⟩, ⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[1,2,6],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m662_21 : Valid m662 (reduce 0 3 2 1) :=
  straightforward rm662_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m662_cells : Bounded m662 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m662_30 ok_m662_21

def m664 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60576⟩]
def rm664_30 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[0,5,6,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m664_30 : Valid m664 (reduce 1 2 3 0) :=
  straightforward rm664_30 (by unfold legal; decide) (by unfold simple; decide)
def rm664_21 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[3,4,5],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m664_21 : Valid m664 (reduce 1 2 2 1) :=
  straightforward rm664_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m664_cells : Bounded m664 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 2 (by decide)
    (by unfold visible; decide) ok_m664_30 ok_m664_21

def m693 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],64672⟩]
def rm693_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],234⟩, ⟨[1,5,6,7],64672⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m693_30 : Valid m693 (reduce 0 2 3 0) :=
  straightforward rm693_30 (by unfold legal; decide) (by unfold simple; decide)
def rm693_21 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1],2⟩, ⟨[1],2⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m693_21 : Valid m693 (reduce 0 2 2 1) :=
  straightforward rm693_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m693_cells : Bounded m693 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 2 (by decide)
    (by unfold visible; decide) ok_m693_30 ok_m693_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
