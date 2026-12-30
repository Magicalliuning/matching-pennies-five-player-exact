import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m236 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59592⟩]
def up_m236 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],59592⟩]
def down_m236 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],59592⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m236_order : Bounded m236 :=
  dichotomy 1 3 up_m236 down_m236
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m237 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60104⟩]
def up_m237 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],236⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[1,2,5,7],60640⟩]
def down_m237 : Route where
  edge := ![edge 0 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,3,4],248⟩, ⟨[2,5,6],200⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],236⟩, ⟨[0,1,2,7],63656⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m237_order : Bounded m237 :=
  dichotomy 0 5 up_m237 down_m237
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m238 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60136⟩]
def up_m238 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],236⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],60136⟩]
def down_m238 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],236⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],60136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m238_order : Bounded m238 :=
  dichotomy 1 3 up_m238 down_m238
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m258 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],63624⟩]
def up_m258 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[3,5,6,7],59592⟩]
def down_m258 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],61056⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m258_order : Bounded m258 :=
  dichotomy 2 6 up_m258 down_m258
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m265 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],64200⟩]
def up_m265 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],61088⟩]
def down_m265 : Route where
  edge := ![edge 0 4 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,3,4],232⟩, ⟨[2,5,6],200⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],232⟩, ⟨[0,1,2,7],64648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m265_order : Bounded m265 :=
  dichotomy 0 5 up_m265 down_m265
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m269 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64232⟩]
def up_m269 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],64232⟩]
def down_m269 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[1,2,5,7],61096⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m269_order : Bounded m269 :=
  dichotomy 1 6 up_m269 down_m269
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
