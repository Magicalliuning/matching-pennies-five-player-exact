import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m341 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],224⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],41088⟩]
def rm341_30 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[2,6],4⟩, ⟨[0,2,3],50⟩, ⟨[0,3,6],224⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m341_30 : Valid m341 (reduce 2 5 3 0) :=
  straightforward rm341_30 (by unfold legal; decide) (by unfold simple; decide)
def rm341_21 : Route where
  edge := ![edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4],8⟩, ⟨[3,4],8⟩, ⟨[0,1,2],224⟩, ⟨[2,6,7],128⟩, ⟨[0,1,6,7],57344⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m341_21 : Valid m341 (reduce 2 5 2 1) :=
  straightforward rm341_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m341_cells : Bounded m341 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m341_30 ok_m341_21

def m355 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64744⟩]
def rm355_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64744⟩, ⟨[1,2,4,5,6],3772833792⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m355_30 : Valid m355 (reduce 0 3 3 0) :=
  straightforward rm355_30 (by unfold legal; decide) (by unfold simple; decide)
def rm355_21 : Route where
  edge := ![edge 1 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 0 2 (by decide)]
  gate := ![⟨[4,5],8⟩, ⟨[0,6],8⟩, ⟨[5,6],8⟩, ⟨[0,1,2],168⟩, ⟨[1,2,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m355_21 : Valid m355 (reduce 0 3 2 1) :=
  straightforward rm355_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m355_cells : Bounded m355 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m355_30 ok_m355_21

def m367 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43136⟩]
def rm367_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],128⟩, ⟨[0,1,6,7],34944⟩, ⟨[2,5,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m367_30 : Valid m367 (reduce 3 4 3 0) :=
  straightforward rm367_30 (by unfold legal; decide) (by unfold simple; decide)
def rm367_21 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1],2⟩, ⟨[1],2⟩, ⟨[3,5],14⟩, ⟨[0,3,6],168⟩, ⟨[0,5,6],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m367_21 : Valid m367 (reduce 3 4 2 1) :=
  straightforward rm367_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m367_cells : Bounded m367 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 4 (by decide)
    (by unfold visible; decide) ok_m367_30 ok_m367_21

def m380 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],34944⟩]
def rm380_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],232⟩, ⟨[1,2,4,5],51200⟩, ⟨[2,5,6,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m380_30 : Valid m380 (reduce 0 3 3 0) :=
  straightforward rm380_30 (by unfold legal; decide) (by unfold simple; decide)
def rm380_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[6],2⟩, ⟨[6],2⟩, ⟨[2,5],8⟩, ⟨[2,5],8⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m380_21 : Valid m380 (reduce 0 3 2 1) :=
  straightforward rm380_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m380_cells : Bounded m380 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m380_30 ok_m380_21

def m381 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],43136⟩]
def rm381_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],224⟩, ⟨[1,4,7],232⟩, ⟨[2,4,5,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m381_30 : Valid m381 (reduce 3 6 3 0) :=
  straightforward rm381_30 (by unfold legal; decide) (by unfold simple; decide)
def rm381_21 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,5],8⟩, ⟨[2,5],8⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m381_21 : Valid m381 (reduce 3 6 2 1) :=
  straightforward rm381_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m381_cells : Bounded m381 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 6 (by decide)
    (by unfold visible; decide) ok_m381_30 ok_m381_21

def m382 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59520⟩]
def rm382_3032 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3032 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm382_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm382_3031 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3031 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm382_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm382_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],50⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],84⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3030 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm382_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm382_3021 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[6],2⟩, ⟨[6],2⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3021 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm382_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm382_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],168⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3020 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm382_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm382_3010 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],200⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_3010 : Valid m382 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm382_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_30 : Valid m382 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m382_3032 ok_m382_3031 ok_m382_3030 ok_m382_3021 ok_m382_3020 ok_m382_3010
def rm382_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],8⟩, ⟨[6,7],8⟩, ⟨[0,1,2],232⟩, ⟨[0,1,3],232⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m382_21 : Valid m382 (reduce 2 5 2 1) :=
  straightforward rm382_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m382_cells : Bounded m382 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m382_30 ok_m382_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
