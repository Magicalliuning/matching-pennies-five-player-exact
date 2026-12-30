import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m208 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60608⟩]
def up_m208 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60608⟩]
def down_m208 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60608⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m208_order : Bounded m208 :=
  dichotomy 1 3 up_m208 down_m208
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m209 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],61120⟩]
def up_m209 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],61120⟩]
def down_m209 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],61120⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m209_order : Bounded m209 :=
  dichotomy 1 3 up_m209 down_m209
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m210 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59616⟩]
def up_m210 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],59616⟩]
def down_m210 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59616⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m210_order : Bounded m210 :=
  dichotomy 1 3 up_m210 down_m210
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m211 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60128⟩]
def up_m211 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60128⟩]
def down_m211 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60128⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m211_order : Bounded m211 :=
  dichotomy 1 3 up_m211 down_m211
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m213 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],61152⟩]
def up_m213 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],61152⟩]
def down_m213 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],61152⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m213_order : Bounded m213 :=
  dichotomy 1 3 up_m213 down_m213
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m226 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59592⟩]
def up_m226 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[3,5,6,7],59592⟩]
def down_m226 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59592⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m226_order : Bounded m226 :=
  dichotomy 2 3 up_m226 down_m226
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
