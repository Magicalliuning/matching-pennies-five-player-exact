import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m56 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59584⟩]
def up_m56 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[3,5,6,7],59584⟩]
def down_m56 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],59584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m56_order : Bounded m56 :=
  dichotomy 2 3 up_m56 down_m56
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m68 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60096⟩]
def up_m68 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],60096⟩]
def down_m68 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60576⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m68_order : Bounded m68 :=
  dichotomy 1 5 up_m68 down_m68
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m76 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59592⟩]
def up_m76 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[3,5,6,7],59592⟩]
def down_m76 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],59592⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m76_order : Bounded m76 :=
  dichotomy 2 3 up_m76 down_m76
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m79 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],59616⟩]
def up_m79 : Route where
  edge := ![edge 0 3 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[1,3,4],224⟩, ⟨[3,4,5],200⟩, ⟨[0,6,7],168⟩, ⟨[2,5,6,7],59616⟩]
def down_m79 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[4,5,7],168⟩, ⟨[2,3,5,6],64128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m79_order : Bounded m79 :=
  dichotomy 3 7 up_m79 down_m79
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m96 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60104⟩]
def up_m96 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],60104⟩]
def down_m96 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m96_order : Bounded m96 :=
  dichotomy 1 5 up_m96 down_m96
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m105 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],51328⟩]
def up_m105 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],51328⟩]
def down_m105 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],57472⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m105_order : Bounded m105 :=
  dichotomy 1 6 up_m105 down_m105
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
