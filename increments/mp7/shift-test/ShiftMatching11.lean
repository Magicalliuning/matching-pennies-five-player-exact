import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m472 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43648⟩]
def up_m472 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[1,4,7],168⟩, ⟨[2,6,7],168⟩, ⟨[0,3,5,6],43144⟩]
def down_m472 : Route where
  edge := ![edge 0 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[1,4,7],168⟩, ⟨[0,6,7],168⟩, ⟨[2,3,5,6],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m472_order : Bounded m472 :=
  dichotomy 0 2 up_m472 down_m472
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m506 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61162⟩]
def up_m506 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[2,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61162⟩]
def down_m506 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],61164⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m506_order : Bounded m506 :=
  dichotomy 1 5 up_m506 down_m506
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m508 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59592⟩]
def up_m508 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],234⟩, ⟨[3,5,6,7],59592⟩]
def down_m508 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59592⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m508_order : Bounded m508 :=
  dichotomy 2 3 up_m508 down_m508
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m521 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59584⟩]
def up_m521 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],234⟩, ⟨[3,5,6,7],59584⟩]
def down_m521 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m521_order : Bounded m521 :=
  dichotomy 2 3 up_m521 down_m521
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m523 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60608⟩]
def up_m523 : Route where
  edge := ![edge 0 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[1,3,4],232⟩, ⟨[3,4,5],232⟩, ⟨[0,6,7],168⟩, ⟨[2,5,6,7],60608⟩]
def down_m523 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],232⟩, ⟨[2,3,5,6],63680⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m523_order : Bounded m523 :=
  dichotomy 3 7 up_m523 down_m523
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m535 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64748⟩]
def up_m535 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],236⟩, ⟨[1,4,7],200⟩]
def down_m535 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,2,4],224⟩, ⟨[0,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64748⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m535_order : Bounded m535 :=
  dichotomy 2 3 up_m535 down_m535
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
