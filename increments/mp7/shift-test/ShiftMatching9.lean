import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m335 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60128⟩]
def up_m335 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60128⟩]
def down_m335 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],60584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m335_order : Bounded m335 :=
  dichotomy 1 6 up_m335 down_m335
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m336 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60640⟩]
def up_m336 : Route where
  edge := ![edge 0 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[1,4,7],232⟩, ⟨[0,6,7],168⟩, ⟨[2,3,5,6],63680⟩]
def down_m336 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],232⟩, ⟨[2,3,5,6],64192⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m336_order : Bounded m336 :=
  dichotomy 3 7 up_m336 down_m336
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m375 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65504⟩]
def up_m375 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[4,6,7],248⟩, ⟨[2,5,6,7],65504⟩]
def down_m375 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[1,2,5,7],65448⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m375_order : Bounded m375 :=
  dichotomy 1 6 up_m375 down_m375
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m384 : List Gate :=
  [⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],43168⟩]
def up_m384 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],224⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],200⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩]
def down_m384 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],200⟩, ⟨[0,3,6],232⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],51336⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m384_order : Bounded m384 :=
  dichotomy 0 5 up_m384 down_m384
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m396 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],248⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43144⟩]
def up_m396 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],128⟩, ⟨[3,4,5],248⟩, ⟨[1,4,7],168⟩, ⟨[5,6,7],234⟩, ⟨[0,2,3,6],34944⟩]
def down_m396 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[3,4,5],248⟩, ⟨[0,3,6],168⟩, ⟨[1,2,4,7],34944⟩, ⟨[2,5,6,7],43144⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m396_order : Bounded m396 :=
  dichotomy 0 7 up_m396 down_m396
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m400 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60072⟩]
def up_m400 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60072⟩]
def down_m400 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,2,7],232⟩, ⟨[1,4,7],232⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m400_order : Bounded m400 :=
  dichotomy 1 6 up_m400 down_m400
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
