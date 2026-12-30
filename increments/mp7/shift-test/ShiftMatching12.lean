import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m557 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],61162⟩]
def up_m557 : Route where
  edge := ![edge 0 1 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,4,7],232⟩, ⟨[2,3,5,6],63688⟩]
def down_m557 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],232⟩, ⟨[4,5,7],232⟩, ⟨[1,2,3,6],61152⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m557_order : Bounded m557 :=
  dichotomy 1 5 up_m557 down_m557
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m576 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],61056⟩]
def up_m576 : Route where
  edge := ![edge 2 3 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 0 1 (by decide), edge 0 1 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[0,2,7],168⟩, ⟨[1,2,7],232⟩]
def down_m576 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[4,5,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m576_order : Bounded m576 :=
  dichotomy 1 7 up_m576 down_m576
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m584 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],59616⟩]
def up_m584 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],234⟩]
def down_m584 : Route where
  edge := ![edge 0 2 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide), edge 1 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 1 4 (by decide)]
  gate := ![⟨[0,3,5],232⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],224⟩, ⟨[1,2,6],224⟩, ⟨[1,4,7],234⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m584_order : Bounded m584 :=
  dichotomy 0 6 up_m584 down_m584
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m586 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],60640⟩]
def up_m586 : Route where
  edge := ![edge 0 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],234⟩, ⟨[0,6,7],168⟩, ⟨[2,3,5,6],63680⟩]
def down_m586 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],232⟩, ⟨[2,3,5,6],64192⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m586_order : Bounded m586 :=
  dichotomy 3 7 up_m586 down_m586
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m587 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],61152⟩]
def up_m587 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,4,5],232⟩, ⟨[1,2,7],234⟩, ⟨[0,6,7],168⟩]
def down_m587 : Route where
  edge := ![edge 0 1 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],232⟩, ⟨[4,5,7],232⟩, ⟨[1,2,3,6],61152⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m587_order : Bounded m587 :=
  dichotomy 3 7 up_m587 down_m587
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m594 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64760⟩]
def up_m594 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩, ⟨[0,2,6,7],43688⟩]
def down_m594 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],232⟩, ⟨[5,6,7],236⟩, ⟨[0,2,3,6],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m594_order : Bounded m594 :=
  dichotomy 3 7 up_m594 down_m594
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
