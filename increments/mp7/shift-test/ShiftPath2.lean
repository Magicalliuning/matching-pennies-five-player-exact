import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def p193 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43168⟩]
def up_p193 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[3,4,5,6,7],2861080576⟩]
def down_p193 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[1,6],8⟩, ⟨[2,3,4],200⟩, ⟨[0,2,5],236⟩, ⟨[0,3,4,5,7],3368585216⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p193_order : Bounded p193 :=
  dichotomy 0 6 up_p193 down_p193
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p255 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43168⟩]
def up_p255 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[1,5,6],168⟩, ⟨[2,5,6],236⟩, ⟨[0,3,4,7],34944⟩]
def down_p255 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],200⟩, ⟨[1,4,6],168⟩, ⟨[2,4,6],236⟩, ⟨[0,3,5,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p255_order : Bounded p255 :=
  dichotomy 4 5 up_p255 down_p255
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p277 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43168⟩]
def up_p277 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[3,5,6,7],60608⟩]
def down_p277 : Route where
  edge := ![edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],224⟩, ⟨[0,1,4,7],51336⟩, ⟨[0,3,5,7],63648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p277_order : Bounded p277 :=
  dichotomy 0 6 up_p277 down_p277
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p280 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],248⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43688⟩]
def up_p280 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],248⟩, ⟨[3,4,5,6,7],2862653568⟩]
def down_p280 : Route where
  edge := ![edge 2 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[1,7],8⟩, ⟨[1,7],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],248⟩, ⟨[0,3,4,5,6],3431516160⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p280_order : Bounded p280 :=
  dichotomy 0 7 up_p280 down_p280
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p283 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43688⟩]
def up_p283 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[5,6,7],234⟩, ⟨[5,6,7],234⟩, ⟨[0,2,3,4],41088⟩, ⟨[1,2,3,4],41088⟩]
def down_p283 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,5,6],236⟩, ⟨[2,5,6],236⟩, ⟨[1,4,7],168⟩, ⟨[0,3,4,7],34944⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p283_order : Bounded p283 :=
  dichotomy 2 7 up_p283 down_p283
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p286 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43688⟩]
def up_p286 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[3,5,6,7],60620⟩]
def down_p286 : Route where
  edge := ![edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],224⟩, ⟨[0,1,4,7],52424⟩, ⟨[0,3,5,7],63728⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p286_order : Bounded p286 :=
  dichotomy 0 6 up_p286 down_p286
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
