import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m106 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],52352⟩]
def up_m106 : Route where
  edge := ![edge 0 1 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 2 3 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[4,5,7],200⟩, ⟨[2,3,5,6],57536⟩]
def down_m106 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],200⟩, ⟨[1,2,6,7],61056⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m106_order : Bounded m106 :=
  dichotomy 2 4 up_m106 down_m106
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m109 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60128⟩]
def up_m109 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,3,4],224⟩, ⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60128⟩]
def down_m109 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60640⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m109_order : Bounded m109 :=
  dichotomy 1 5 up_m109 down_m109
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m110 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],63688⟩]
def up_m110 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[3,5,6,7],59592⟩]
def down_m110 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],63688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m110_order : Bounded m110 :=
  dichotomy 2 3 up_m110 down_m110
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m125 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60072⟩]
def up_m125 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,3,4],224⟩, ⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60072⟩]
def down_m125 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60616⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m125_order : Bounded m125 :=
  dichotomy 1 5 up_m125 down_m125
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m138 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60640⟩]
def up_m138 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[3,5,6,7],60640⟩]
def down_m138 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[2,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60640⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m138_order : Bounded m138 :=
  dichotomy 2 3 up_m138 down_m138
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m141 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64200⟩]
def up_m141 : Route where
  edge := ![edge 0 2 (by decide), edge 0 1 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[1,3,4],224⟩, ⟨[0,2,6],168⟩, ⟨[4,5,7],168⟩, ⟨[2,5,6,7],64200⟩]
def down_m141 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m141_order : Bounded m141 :=
  dichotomy 1 5 up_m141 down_m141
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
