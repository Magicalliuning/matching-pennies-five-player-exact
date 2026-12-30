import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m92 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43136⟩]
def rm92_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],128⟩, ⟨[0,1,6,7],34944⟩, ⟨[2,5,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m92_30 : Valid m92 (reduce 3 4 3 0) :=
  straightforward rm92_30 (by unfold legal; decide) (by unfold simple; decide)
def rm92_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1],8⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],162⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m92_21 : Valid m92 (reduce 3 4 2 1) :=
  straightforward rm92_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m92_cells : Bounded m92 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m92_30 ok_m92_21

def m94 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59560⟩]
def rm94_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,5,6,7],59560⟩, ⟨[2,3,4,6,7],4034961536⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m94_30 : Valid m94 (reduce 0 1 3 0) :=
  straightforward rm94_30 (by unfold legal; decide) (by unfold simple; decide)
def rm94_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[4,7],8⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m94_21 : Valid m94 (reduce 0 1 2 1) :=
  straightforward rm94_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m94_cells : Bounded m94 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m94_30 ok_m94_21

def m107 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60576⟩]
def rm107_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,4,6,7],52352⟩, ⟨[2,5,6,7],60576⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m107_30 : Valid m107 (reduce 0 1 3 0) :=
  straightforward rm107_30 (by unfold legal; decide) (by unfold simple; decide)
def rm107_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6,7],43008⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m107_21 : Valid m107 (reduce 0 1 2 1) :=
  straightforward rm107_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m107_cells : Bounded m107 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m107_30 ok_m107_21

def m123 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43144⟩]
def rm123_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],168⟩, ⟨[1,2,4,5],34944⟩, ⟨[2,5,6,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m123_30 : Valid m123 (reduce 0 3 3 0) :=
  straightforward rm123_30 (by unfold legal; decide) (by unfold simple; decide)
def rm123_21 : Route where
  edge := ![edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1,4],8⟩, ⟨[1,4],8⟩, ⟨[2,5],8⟩, ⟨[2,5],8⟩, ⟨[0,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m123_21 : Valid m123 (reduce 0 3 2 1) :=
  straightforward rm123_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m123_cells : Bounded m123 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m123_30 ok_m123_21

def m140 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],63656⟩]
def rm140_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,5,6,7],63656⟩, ⟨[2,3,4,6,7],4034961536⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m140_30 : Valid m140 (reduce 0 1 3 0) :=
  straightforward rm140_30 (by unfold legal; decide) (by unfold simple; decide)
def rm140_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[4,7],8⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m140_21 : Valid m140 (reduce 0 1 2 1) :=
  straightforward rm140_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m140_cells : Bounded m140 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m140_30 ok_m140_21

def m150 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43168⟩]
def rm150_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],128⟩, ⟨[0,1,6,7],34944⟩, ⟨[2,5,6,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m150_30 : Valid m150 (reduce 3 4 3 0) :=
  straightforward rm150_30 (by unfold legal; decide) (by unfold simple; decide)
def rm150_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1],8⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],162⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m150_21 : Valid m150 (reduce 3 4 2 1) :=
  straightforward rm150_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m150_cells : Bounded m150 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m150_30 ok_m150_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
