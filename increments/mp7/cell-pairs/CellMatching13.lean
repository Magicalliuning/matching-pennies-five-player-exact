import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def m705 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],248⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43688⟩]
def rm705_30 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0],1⟩, ⟨[0],1⟩, ⟨[1,4,5],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m705_30 : Valid m705 (reduce 0 3 3 0) :=
  straightforward rm705_30 (by unfold legal; decide) (by unfold simple; decide)
def rm705_21 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[5],2⟩, ⟨[5],2⟩, ⟨[0,6],8⟩, ⟨[0,6],8⟩, ⟨[1,4,7],168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 3800000 in
theorem ok_m705_21 : Valid m705 (reduce 0 3 2 1) :=
  straightforward rm705_21 (by unfold legal; decide) (by unfold simple; decide)
theorem m705_cells : Bounded m705 :=
  two_cells ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)] 0 3 (by decide)
    (by unfold visible; decide) ok_m705_30 ok_m705_21

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
