import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m202 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59520⟩]
def up_m202 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],59520⟩]
def down_m202 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59520⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m202_order : Bounded m202 :=
  dichotomy 1 3 up_m202 down_m202
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m203 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60544⟩]
def up_m203 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60544⟩]
def down_m203 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60544⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m203_order : Bounded m203 :=
  dichotomy 1 3 up_m203 down_m203
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m204 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59552⟩]
def up_m204 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],59552⟩]
def down_m204 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59552⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m204_order : Bounded m204 :=
  dichotomy 1 3 up_m204 down_m204
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m205 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60576⟩]
def up_m205 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60576⟩]
def down_m205 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60576⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m205_order : Bounded m205 :=
  dichotomy 1 3 up_m205 down_m205
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m206 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59584⟩]
def up_m206 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],59584⟩]
def down_m206 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m206_order : Bounded m206 :=
  dichotomy 1 3 up_m206 down_m206
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m207 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60096⟩]
def up_m207 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60096⟩]
def down_m207 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60096⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m207_order : Bounded m207 :=
  dichotomy 1 3 up_m207 down_m207
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
