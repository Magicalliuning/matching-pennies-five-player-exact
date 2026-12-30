import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m278 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],52352⟩]
def up_m278 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[3,4,5],224⟩, ⟨[4,6,7],248⟩, ⟨[2,5,6,7],52352⟩]
def down_m278 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],224⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[1,2,5,7],61568⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m278_order : Bounded m278 :=
  dichotomy 1 6 up_m278 down_m278
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m288 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],51328⟩]
def up_m288 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],51328⟩]
def down_m288 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],51328⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m288_order : Bounded m288 :=
  dichotomy 1 3 up_m288 down_m288
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m290 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],52352⟩]
def up_m290 : Route where
  edge := ![edge 0 2 (by decide), edge 0 2 (by decide), edge 0 4 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,1,6],168⟩, ⟨[3,4,7],236⟩, ⟨[2,5,6,7],52352⟩]
def down_m290 : Route where
  edge := ![edge 0 2 (by decide), edge 1 3 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,2,3],168⟩, ⟨[1,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],236⟩, ⟨[2,5,6,7],52352⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m290_order : Bounded m290 :=
  dichotomy 1 3 up_m290 down_m290
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m309 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61160⟩]
def up_m309 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,3,4],224⟩, ⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61160⟩]
def down_m309 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],61160⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m309_order : Bounded m309 :=
  dichotomy 1 5 up_m309 down_m309
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m310 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],224⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],52424⟩]
def up_m310 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,2,5],224⟩, ⟨[0,3,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],234⟩, ⟨[2,4,5,7],61664⟩]
def down_m310 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,4],168⟩, ⟨[3,5,6],200⟩, ⟨[1,4,7],234⟩, ⟨[2,5,6,7],52424⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m310_order : Bounded m310 :=
  dichotomy 4 6 up_m310 down_m310
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m334 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59616⟩]
def up_m334 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[3,5,6],232⟩, ⟨[1,4,7],232⟩]
def down_m334 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59616⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m334_order : Bounded m334 :=
  dichotomy 2 3 up_m334 down_m334
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
