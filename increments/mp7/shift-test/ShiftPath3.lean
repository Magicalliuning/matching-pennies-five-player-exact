import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def p320 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43168⟩]
def up_p320 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[3,5,6,7],64736⟩]
def down_p320 : Route where
  edge := ![edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],224⟩, ⟨[0,1,4,7],51336⟩, ⟨[0,3,5,7],64168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p320_order : Bounded p320 :=
  dichotomy 0 6 up_p320 down_p320
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p325 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],248⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43688⟩]
def up_p325 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 1 2 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[3,4,7],234⟩, ⟨[3,4,7],234⟩, ⟨[0,2,5,6],43648⟩, ⟨[1,2,5,6],43648⟩]
def down_p325 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 0 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,3,4],236⟩, ⟨[1,6,7],168⟩, ⟨[0,5,6,7],43168⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p325_order : Bounded p325 :=
  dichotomy 2 7 up_p325 down_p325
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p332 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def up_p332 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],236⟩, ⟨[3,5,6,7],64748⟩]
def down_p332 : Route where
  edge := ![edge 3 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 0 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],224⟩, ⟨[0,1,4,7],52424⟩, ⟨[0,3,5,7],64248⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p332_order : Bounded p332 :=
  dichotomy 0 6 up_p332 down_p332
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p365 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def up_p365 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[3,4,5,7],61162⟩]
def down_p365 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,7],8⟩, ⟨[0,7],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[1,3,4,5],64748⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p365_order : Bounded p365 :=
  dichotomy 1 7 up_p365 down_p365
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p379 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43144⟩]
def up_p379 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[3,4,5,7],61128⟩]
def down_p379 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 2 3 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,7],8⟩, ⟨[0,7],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[1,3,4,5],63720⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p379_order : Bounded p379 :=
  dichotomy 1 7 up_p379 down_p379
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p387 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43136⟩]
def up_p387 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[3,4,5,6,7],4005611520⟩]
def down_p387 : Route where
  edge := ![edge 0 1 (by decide), edge 2 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide)]
  gate := ![⟨[0,7],8⟩, ⟨[0,7],8⟩, ⟨[2,3,4],236⟩, ⟨[2,5,6],236⟩, ⟨[1,3,4,5,6],4175994880⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p387_order : Bounded p387 :=
  dichotomy 1 7 up_p387 down_p387
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
