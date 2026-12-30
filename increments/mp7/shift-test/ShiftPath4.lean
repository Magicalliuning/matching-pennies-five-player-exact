import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def p388 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43648⟩]
def up_p388 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[3,4,5,6,7],4007708672⟩]
def down_p388 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,7],8⟩, ⟨[0,7],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[1,3,4,5,6],4175996928⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p388_order : Bounded p388 :=
  dichotomy 1 7 up_p388 down_p388
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p391 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],254⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43688⟩]
def up_p391 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5],14⟩, ⟨[2,3,4],234⟩, ⟨[1,4,6,7],43688⟩, ⟨[0,3,5,6,7],2829625504⟩]
def down_p391 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],254⟩, ⟨[1,4,7],168⟩, ⟨[2,3,4,6],61418⟩, ⟨[0,3,5,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p391_order : Bounded p391 :=
  dichotomy 2 7 up_p391 down_p391
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
