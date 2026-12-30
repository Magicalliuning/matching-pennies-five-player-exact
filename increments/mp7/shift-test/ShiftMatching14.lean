import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m692 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],63648⟩]
def up_m692 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,5,6],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩, ⟨[0,2,4,7],43136⟩]
def down_m692 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,6,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m692_order : Bounded m692 :=
  dichotomy 4 6 up_m692 down_m692
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m743 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65276⟩]
def up_m743 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,2,4],224⟩, ⟨[0,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65276⟩]
def down_m743 : Route where
  edge := ![edge 0 3 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[3,4,6],200⟩, ⟨[0,1,7],168⟩, ⟨[2,5,6,7],65276⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m743_order : Bounded m743 :=
  dichotomy 0 4 up_m743 down_m743
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m763 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],254⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43144⟩]
def up_m763 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],128⟩, ⟨[0,1,2],128⟩, ⟨[3,4,5],254⟩, ⟨[5,6,7],234⟩, ⟨[3,4,6,7],64200⟩]
def down_m763 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1,7],8⟩, ⟨[1,7],8⟩, ⟨[3,4,5],254⟩, ⟨[0,5,6],236⟩, ⟨[0,3,4,6],64200⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m763_order : Bounded m763 :=
  dichotomy 0 7 up_m763 down_m763
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
