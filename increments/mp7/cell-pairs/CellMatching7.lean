import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m385 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59552⟩]
def rm385_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],232⟩, ⟨[0,2,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m385_30 : Valid m385 (reduce 3 5 3 0) :=
  straightforward rm385_30 (by unfold legal; decide) (by unfold simple; decide)
def rm385_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],232⟩, ⟨[0,3,6],224⟩, ⟨[2,6,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m385_21 : Valid m385 (reduce 3 5 2 1) :=
  straightforward rm385_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m385_cells : Bounded m385 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 5 (by decide)
    (by unfold visible; decide) ok_m385_30 ok_m385_21

def m386 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60096⟩]
def rm386_3032 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3032 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm386_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm386_3031 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3031 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm386_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm386_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],50⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],84⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3030 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm386_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm386_3021 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[6],2⟩, ⟨[6],2⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3021 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm386_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm386_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],168⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3020 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm386_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm386_3010 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],200⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_3010 : Valid m386 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm386_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_30 : Valid m386 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m386_3032 ok_m386_3031 ok_m386_3030 ok_m386_3021 ok_m386_3020 ok_m386_3010
def rm386_2132 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],14⟩, ⟨[0,3],14⟩, ⟨[1,3],14⟩, ⟨[2,7],14⟩, ⟨[2,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2132 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 3 2) :=
  straightforward rm386_2132 (by unfold legal; decide) (by unfold simple; decide)
def rm386_2131 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1],14⟩, ⟨[0,1],14⟩, ⟨[3,4],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2131 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 3 1) :=
  straightforward rm386_2131 (by unfold legal; decide) (by unfold simple; decide)
def rm386_2130 : Route where
  edge := ![edge 0 4 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[3],2⟩, ⟨[3],2⟩, ⟨[2,7],4⟩, ⟨[2,7],4⟩, ⟨[0,1,4],224⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2130 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 3 0) :=
  straightforward rm386_2130 (by unfold legal; decide) (by unfold simple; decide)
def rm386_2121 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[1,7],14⟩, ⟨[1,7],14⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2121 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 2 1) :=
  straightforward rm386_2121 (by unfold legal; decide) (by unfold simple; decide)
def rm386_2120 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[3,4],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2120 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 2 0) :=
  straightforward rm386_2120 (by unfold legal; decide) (by unfold simple; decide)
def rm386_2110 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,2],2⟩, ⟨[3,4],8⟩, ⟨[3,7],8⟩, ⟨[4,7],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_2110 : Valid m386 ((reduce 2 5 2 1) ∘ reduce 2 6 1 0) :=
  straightforward rm386_2110 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m386_21 : Valid m386 (reduce 2 5 2 1) :=
  subcases 2 6 (by decide) ok_m386_2132 ok_m386_2131 ok_m386_2130 ok_m386_2121 ok_m386_2120 ok_m386_2110
theorem m386_cells : Bounded m386 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m386_30 ok_m386_21

def m388 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60128⟩]
def rm388_30 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[3],1⟩, ⟨[3],1⟩, ⟨[0,1,2],232⟩, ⟨[0,2,6],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m388_30 : Valid m388 (reduce 3 5 3 0) :=
  straightforward rm388_30 (by unfold legal; decide) (by unfold simple; decide)
def rm388_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],232⟩, ⟨[0,3,6],232⟩, ⟨[2,6,7],236⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m388_21 : Valid m388 (reduce 3 5 2 1) :=
  straightforward rm388_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m388_cells : Bounded m388 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 3 5 (by decide)
    (by unfold visible; decide) ok_m388_30 ok_m388_21

def m389 : List Gate :=
  [⟨[0,1,2],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61152⟩]
def rm389_3032 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3032 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm389_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm389_3031 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],13⟩, ⟨[0,6],13⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3031 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm389_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm389_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],50⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],84⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3030 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm389_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm389_3021 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[6],2⟩, ⟨[6],2⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3021 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm389_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm389_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],168⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3020 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm389_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm389_3010 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],1⟩, ⟨[0,6],4⟩, ⟨[2,6],4⟩, ⟨[1,4,7],200⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_3010 : Valid m389 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm389_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_30 : Valid m389 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m389_3032 ok_m389_3031 ok_m389_3030 ok_m389_3021 ok_m389_3020 ok_m389_3010
def rm389_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],14⟩, ⟨[6,7],14⟩, ⟨[0,1,2],232⟩, ⟨[0,1,3],232⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m389_21 : Valid m389 (reduce 2 5 2 1) :=
  straightforward rm389_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m389_cells : Bounded m389 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m389_30 ok_m389_21

def m398 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43688⟩]
def rm398_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,7],168⟩, ⟨[1,2,4,5],34944⟩, ⟨[2,5,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m398_30 : Valid m398 (reduce 0 3 3 0) :=
  straightforward rm398_30 (by unfold legal; decide) (by unfold simple; decide)
def rm398_21 : Route where
  edge := ![edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1,4],8⟩, ⟨[1,4],8⟩, ⟨[2,5],8⟩, ⟨[2,5],8⟩, ⟨[0,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m398_21 : Valid m398 (reduce 0 3 2 1) :=
  straightforward rm398_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m398_cells : Bounded m398 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m398_30 ok_m398_21

def m399 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59560⟩]
def rm399_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m399_30 : Valid m399 (reduce 2 5 3 0) :=
  straightforward rm399_30 (by unfold legal; decide) (by unfold simple; decide)
def rm399_21 : Route where
  edge := ![edge 0 1 (by decide), edge 1 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[2,3,4],212⟩, ⟨[1,4,7],232⟩, ⟨[3,6,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m399_21 : Valid m399 (reduce 2 5 2 1) :=
  straightforward rm399_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m399_cells : Bounded m399 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m399_30 ok_m399_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
