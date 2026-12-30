import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m7 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],168⟩, ⟨[0,3,6],128⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],41088⟩]
def rm7_30 : Route where
  edge := ![edge 0 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2,3],4⟩, ⟨[2,6],4⟩, ⟨[0,3,6],128⟩, ⟨[1,4,7],168⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m7_30 : Valid m7 (reduce 2 5 3 0) :=
  straightforward rm7_30 (by unfold legal; decide) (by unfold simple; decide)
def rm7_21 : Route where
  edge := ![edge 1 3 (by decide), edge 0 2 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1,4],8⟩, ⟨[3,4],8⟩, ⟨[1,7],8⟩, ⟨[0,3,6],128⟩, ⟨[2,6,7],128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m7_21 : Valid m7 (reduce 2 5 2 1) :=
  straightforward rm7_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m7_cells : Bounded m7 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m7_30 ok_m7_21

def m22 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],34944⟩]
def rm22_30 : Route where
  edge := ![edge 0 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,3],2⟩, ⟨[3,5],4⟩, ⟨[0,1,2],128⟩, ⟨[1,4,7],168⟩, ⟨[2,4,5,7],41088⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m22_30 : Valid m22 (reduce 3 6 3 0) :=
  straightforward rm22_30 (by unfold legal; decide) (by unfold simple; decide)
def rm22_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,5],8⟩, ⟨[2,5],8⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m22_21 : Valid m22 (reduce 3 6 2 1) :=
  straightforward rm22_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m22_cells : Bounded m22 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 6 (by decide)
    (by unfold visible; decide) ok_m22_30 ok_m22_21

def m39 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59520⟩]
def r0m39_30 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2,4],4⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],50⟩, ⟨[1,4,7],200⟩]
def r1m39_30 : Route where
  edge := ![edge 1 2 (by decide), edge 1 2 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2,4],4⟩, ⟨[0,1,3],168⟩, ⟨[0,1,3],168⟩, ⟨[2,6,7],84⟩, ⟨[4,6,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m39_30 : Valid m39 (reduce 2 5 3 0) :=
  ordered 6 1 r0m39_30 r1m39_30
    (by unfold legal; decide) (by unfold permitted monotest; decide)
    (by unfold legal; decide) (by unfold permitted monotest; decide)
def rm39_21 : Route where
  edge := ![edge 0 3 (by decide), edge 3 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,4],8⟩, ⟨[6,7],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[1,3,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m39_21 : Valid m39 (reduce 2 5 2 1) :=
  straightforward rm39_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m39_cells : Bounded m39 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m39_30 ok_m39_21

def m62 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59528⟩]
def rm62_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m62_30 : Valid m62 (reduce 2 5 3 0) :=
  straightforward rm62_30 (by unfold legal; decide) (by unfold simple; decide)
def rm62_21 : Route where
  edge := ![edge 0 3 (by decide), edge 3 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,4],8⟩, ⟨[6,7],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],168⟩, ⟨[1,3,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m62_21 : Valid m62 (reduce 2 5 2 1) :=
  straightforward rm62_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m62_cells : Bounded m62 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m62_30 ok_m62_21

def m67 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59552⟩]
def rm67_30 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],200⟩, ⟨[2,4,6,7],51328⟩, ⟨[2,5,6,7],59552⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m67_30 : Valid m67 (reduce 0 1 3 0) :=
  straightforward rm67_30 (by unfold legal; decide) (by unfold simple; decide)
def rm67_21 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,2],8⟩, ⟨[4,7],8⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6,7],43008⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m67_21 : Valid m67 (reduce 0 1 2 1) :=
  straightforward rm67_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m67_cells : Bounded m67 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 1 (by decide)
    (by unfold visible; decide) ok_m67_30 ok_m67_21

def m82 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],63624⟩]
def rm82_3032 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[4],2⟩, ⟨[4],2⟩, ⟨[1,5,6,7],21572⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3032 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm82_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm82_3031 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[4,5,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3031 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm82_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm82_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4],4⟩, ⟨[4,5,7],168⟩, ⟨[1,5,6,7],21572⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3030 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm82_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm82_3021 : Route where
  edge := ![edge 0 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],2⟩, ⟨[1,5],4⟩, ⟨[4,5],8⟩, ⟨[0,6],8⟩, ⟨[4,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3021 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm82_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm82_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3020 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm82_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm82_3010 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1,4],4⟩, ⟨[1,5],4⟩, ⟨[4,5],8⟩, ⟨[0,6],4⟩, ⟨[0,6],4⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_3010 : Valid m82 ((reduce 1 2 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm82_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_30 : Valid m82 (reduce 1 2 3 0) :=
  subcases 0 3 (by decide) ok_m82_3032 ok_m82_3031 ok_m82_3030 ok_m82_3021 ok_m82_3020 ok_m82_3010
def rm82_21 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[4,7],8⟩, ⟨[3,4,5],200⟩, ⟨[1,5,6,7],62464⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m82_21 : Valid m82 (reduce 1 2 2 1) :=
  straightforward rm82_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m82_cells : Bounded m82 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 2 (by decide)
    (by unfold visible; decide) ok_m82_30 ok_m82_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
