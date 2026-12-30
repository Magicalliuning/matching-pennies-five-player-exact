import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m221 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59528⟩]
def rm221_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m221_30 : Valid m221 (reduce 2 5 3 0) :=
  straightforward rm221_30 (by unfold legal; decide) (by unfold simple; decide)
def rm221_21 : Route where
  edge := ![edge 0 2 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[2,3,4],212⟩, ⟨[1,4,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m221_21 : Valid m221 (reduce 2 5 2 1) :=
  straightforward rm221_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m221_cells : Bounded m221 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m221_30 ok_m221_21

def m223 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60552⟩]
def rm223_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43136⟩, ⟨[2,5,6,7],60552⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m223_30 : Valid m223 (reduce 1 4 3 0) :=
  straightforward rm223_30 (by unfold legal; decide) (by unfold simple; decide)
def rm223_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m223_21 : Valid m223 (reduce 1 4 2 1) :=
  straightforward rm223_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m223_cells : Bounded m223 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m223_30 ok_m223_21

def m228 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60616⟩]
def rm228_30 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],168⟩, ⟨[2,5,6,7],60616⟩, ⟨[0,1,5,6,7],2862645376⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m228_30 : Valid m228 (reduce 3 4 3 0) :=
  straightforward rm228_30 (by unfold legal; decide) (by unfold simple; decide)
def rm228_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,3,7],178⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m228_21 : Valid m228 (reduce 3 4 2 1) :=
  straightforward rm228_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m228_cells : Bounded m228 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m228_30 ok_m228_21

def m229 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61128⟩]
def rm229_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_30 : Valid m229 (reduce 2 5 3 0) :=
  straightforward rm229_30 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2132 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,4],14⟩, ⟨[2,7],14⟩, ⟨[4,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2132 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 3 2) :=
  straightforward rm229_2132 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2131 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[7],2⟩, ⟨[7],2⟩, ⟨[2,4],4⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2131 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 3 1) :=
  straightforward rm229_2131 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2130 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],138⟩, ⟨[0,1,7],168⟩, ⟨[2,6,7],216⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2130 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 3 0) :=
  straightforward rm229_2130 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2121 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2],1⟩, ⟨[2],1⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2121 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 2 1) :=
  straightforward rm229_2121 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2120 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,4],13⟩, ⟨[2,4],13⟩, ⟨[6,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2120 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 2 0) :=
  straightforward rm229_2120 (by unfold legal; decide) (by unfold simple; decide)
def rm229_2110 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,4],8⟩, ⟨[1,4],8⟩, ⟨[2,6],8⟩, ⟨[2,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_2110 : Valid m229 ((reduce 2 5 2 1) ∘ reduce 2 3 1 0) :=
  straightforward rm229_2110 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m229_21 : Valid m229 (reduce 2 5 2 1) :=
  subcases 2 3 (by decide) ok_m229_2132 ok_m229_2131 ok_m229_2130 ok_m229_2121 ok_m229_2120 ok_m229_2110
theorem m229_cells : Bounded m229 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m229_30 ok_m229_21

def m259 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64648⟩]
def rm259_30 : Route where
  edge := ![edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6,7],64648⟩, ⟨[0,2,3,5,7],2862647296⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m259_30 : Valid m259 (reduce 1 4 3 0) :=
  straightforward rm259_30 (by unfold legal; decide) (by unfold simple; decide)
def rm259_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m259_21 : Valid m259 (reduce 1 4 2 1) :=
  straightforward rm259_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m259_cells : Bounded m259 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m259_30 ok_m259_21

def m261 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64680⟩]
def rm261_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,5,6,7],64680⟩, ⟨[2,3,4,6,7],4039155840⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m261_30 : Valid m261 (reduce 0 1 3 0) :=
  straightforward rm261_30 (by unfold legal; decide) (by unfold simple; decide)
def rm261_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[3,4,5],200⟩, ⟨[5,6,7],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m261_21 : Valid m261 (reduce 0 1 2 1) :=
  straightforward rm261_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m261_cells : Bounded m261 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m261_30 ok_m261_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
