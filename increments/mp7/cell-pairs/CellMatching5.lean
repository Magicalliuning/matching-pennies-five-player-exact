import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m266 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64712⟩]
def rm266_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],232⟩, ⟨[3,5,6,7],59592⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m266_30 : Valid m266 (reduce 0 2 3 0) :=
  straightforward rm266_30 (by unfold legal; decide) (by unfold simple; decide)
def rm266_21 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[5,6,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m266_21 : Valid m266 (reduce 0 2 2 1) :=
  straightforward rm266_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m266_cells : Bounded m266 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 2 (by decide)
    (by unfold visible; decide) ok_m266_30 ok_m266_21

def m267 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],65224⟩]
def rm267_3032 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[2,4],13⟩, ⟨[1,2,7],178⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3032 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 3 2) :=
  straightforward rm267_3032 (by unfold legal; decide) (by unfold simple; decide)
def rm267_3031 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],7⟩, ⟨[0,6],13⟩, ⟨[2,6],13⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3031 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 3 1) :=
  straightforward rm267_3031 (by unfold legal; decide) (by unfold simple; decide)
def rm267_3030 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,2,4],178⟩, ⟨[1,4,7],232⟩, ⟨[2,6,7],213⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3030 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 3 0) :=
  straightforward rm267_3030 (by unfold legal; decide) (by unfold simple; decide)
def rm267_3021 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],8⟩, ⟨[0,6],8⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3021 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 2 1) :=
  straightforward rm267_3021 (by unfold legal; decide) (by unfold simple; decide)
def rm267_3020 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩, ⟨[],0⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3020 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 2 0) :=
  straightforward rm267_3020 (by unfold legal; decide) (by unfold simple; decide)
def rm267_3010 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[2],1⟩, ⟨[2],1⟩, ⟨[0,6],4⟩, ⟨[0,6],4⟩, ⟨[1,4,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_3010 : Valid m267 ((reduce 2 5 3 0) ∘ reduce 0 3 1 0) :=
  straightforward rm267_3010 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_30 : Valid m267 (reduce 2 5 3 0) :=
  subcases 0 3 (by decide) ok_m267_3032 ok_m267_3031 ok_m267_3030 ok_m267_3021 ok_m267_3020 ok_m267_3010
def rm267_2132 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2,4],14⟩, ⟨[2,7],14⟩, ⟨[4,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2132 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 3 2) :=
  straightforward rm267_2132 (by unfold legal; decide) (by unfold simple; decide)
def rm267_2131 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[7],2⟩, ⟨[7],2⟩, ⟨[2,4],4⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2131 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 3 1) :=
  straightforward rm267_2131 (by unfold legal; decide) (by unfold simple; decide)
def rm267_2130 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[4],2⟩, ⟨[4],2⟩, ⟨[0,1,2],138⟩, ⟨[0,1,7],168⟩, ⟨[2,6,7],216⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2130 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 3 0) :=
  straightforward rm267_2130 (by unfold legal; decide) (by unfold simple; decide)
def rm267_2121 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0],2⟩, ⟨[0],2⟩, ⟨[2],1⟩, ⟨[2],1⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2121 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 2 1) :=
  straightforward rm267_2121 (by unfold legal; decide) (by unfold simple; decide)
def rm267_2120 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,4],13⟩, ⟨[2,4],13⟩, ⟨[6,7],14⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2120 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 2 0) :=
  straightforward rm267_2120 (by unfold legal; decide) (by unfold simple; decide)
def rm267_2110 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,4],8⟩, ⟨[1,4],8⟩, ⟨[2,6],8⟩, ⟨[2,6],8⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_2110 : Valid m267 ((reduce 2 5 2 1) ∘ reduce 2 3 1 0) :=
  straightforward rm267_2110 (by unfold legal; decide) (by unfold simple; decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m267_21 : Valid m267 (reduce 2 5 2 1) :=
  subcases 2 3 (by decide) ok_m267_2132 ok_m267_2131 ok_m267_2130 ok_m267_2121 ok_m267_2120 ok_m267_2110
theorem m267_cells : Bounded m267 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m267_30 ok_m267_21

def m268 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65480⟩]
def rm268_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],248⟩, ⟨[3,5,6,7],60104⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m268_30 : Valid m268 (reduce 0 2 3 0) :=
  straightforward rm268_30 (by unfold legal; decide) (by unfold simple; decide)
def rm268_21 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[5,6,7],248⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m268_21 : Valid m268 (reduce 0 2 2 1) :=
  straightforward rm268_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m268_cells : Bounded m268 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 2 (by decide)
    (by unfold visible; decide) ok_m268_30 ok_m268_21

def m326 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59552⟩]
def rm326_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,3,6],168⟩, ⟨[2,3,6],84⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m326_30 : Valid m326 (reduce 2 5 3 0) :=
  straightforward rm326_30 (by unfold legal; decide) (by unfold simple; decide)
def rm326_21 : Route where
  edge := ![edge 0 1 (by decide), edge 1 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,6],8⟩, ⟨[0,1,2],168⟩, ⟨[2,3,4],212⟩, ⟨[1,4,7],232⟩, ⟨[3,6,7],200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m326_21 : Valid m326 (reduce 2 5 2 1) :=
  straightforward rm326_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m326_cells : Bounded m326 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m326_30 ok_m326_21

def m327 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60576⟩]
def rm327_30 : Route where
  edge := ![edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1],1⟩, ⟨[1],1⟩, ⟨[0,3,6],168⟩, ⟨[0,2,5,7],43144⟩, ⟨[2,5,6,7],60576⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m327_30 : Valid m327 (reduce 1 4 3 0) :=
  straightforward rm327_30 (by unfold legal; decide) (by unfold simple; decide)
def rm327_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[7],2⟩, ⟨[7],2⟩, ⟨[0,1,2],168⟩, ⟨[0,2,3],168⟩, ⟨[1,3,5],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m327_21 : Valid m327 (reduce 1 4 2 1) :=
  straightforward rm327_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m327_cells : Bounded m327 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 1 4 (by decide)
    (by unfold visible; decide) ok_m327_30 ok_m327_21

def m337 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61152⟩]
def rm337_30 : Route where
  edge := ![edge 0 1 (by decide), edge 3 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2],2⟩, ⟨[0,3,6],168⟩, ⟨[2,3,6],84⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m337_30 : Valid m337 (reduce 2 5 3 0) :=
  straightforward rm337_30 (by unfold legal; decide) (by unfold simple; decide)
def rm337_21 : Route where
  edge := ![edge 2 3 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[6,7],14⟩, ⟨[6,7],14⟩, ⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[2,3,4],212⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m337_21 : Valid m337 (reduce 2 5 2 1) :=
  straightforward rm337_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m337_cells : Bounded m337 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 2 5 (by decide)
    (by unfold visible; decide) ok_m337_30 ok_m337_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
