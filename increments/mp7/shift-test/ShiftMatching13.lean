import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m598 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64234⟩]
def up_m598 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],61096⟩]
def down_m598 : Route where
  edge := ![edge 0 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,3,4],232⟩, ⟨[2,5,6],200⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],232⟩, ⟨[0,1,2,7],64712⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m598_order : Bounded m598 :=
  dichotomy 0 5 up_m598 down_m598
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m599 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65258⟩]
def up_m599 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,2,4],224⟩, ⟨[0,3,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],65258⟩]
def down_m599 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],61164⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m599_order : Bounded m599 :=
  dichotomy 1 5 up_m599 down_m599
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m622 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],63616⟩]
def up_m622 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,5,6],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩, ⟨[0,2,4,7],43136⟩]
def down_m622 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,6,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m622_order : Bounded m622 :=
  dichotomy 4 6 up_m622 down_m622
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m624 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],64640⟩]
def up_m624 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,4,5,7],64640⟩]
def down_m624 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,4],168⟩, ⟨[3,4,5],232⟩, ⟨[1,6,7],232⟩, ⟨[2,5,6,7],64640⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m624_order : Bounded m624 :=
  dichotomy 4 6 up_m624 down_m624
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m632 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],63712⟩]
def up_m632 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],234⟩]
def down_m632 : Route where
  edge := ![edge 0 2 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,3,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],224⟩, ⟨[1,2,6],224⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m632_order : Bounded m632 :=
  dichotomy 0 6 up_m632 down_m632
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m665 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],61088⟩]
def up_m665 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[1,2,7],232⟩, ⟨[0,6,7],168⟩]
def down_m665 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],232⟩, ⟨[4,5,7],232⟩, ⟨[1,2,3,6],61152⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m665_order : Bounded m665 :=
  dichotomy 3 7 up_m665 down_m665
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
