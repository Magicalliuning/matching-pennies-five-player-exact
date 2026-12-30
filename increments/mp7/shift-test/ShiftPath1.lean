import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def p37 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43648⟩]
def up_p37 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,3,5],168⟩, ⟨[1,4,6,7],43648⟩, ⟨[0,5,6,7],43136⟩]
def down_p37 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43136⟩, ⟨[1,4,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p37_order : Bounded p37 :=
  dichotomy 3 6 up_p37 down_p37
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p58 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43648⟩]
def up_p58 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,3,5],168⟩, ⟨[1,4,6,7],43648⟩, ⟨[0,5,6,7],43168⟩]
def down_p58 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43136⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p58_order : Bounded p58 :=
  dichotomy 3 6 up_p58 down_p58
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p62 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43648⟩]
def up_p62 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,3,5],168⟩, ⟨[1,4,6,7],43648⟩, ⟨[0,5,6,7],43648⟩]
def down_p62 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,4,6],168⟩, ⟨[2,5,6],168⟩, ⟨[1,3,4,7],43648⟩, ⟨[0,3,5,7],43648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p62_order : Bounded p62 :=
  dichotomy 3 6 up_p62 down_p62
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p97 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43144⟩, ⟨[1,4,6,7],43688⟩]
def up_p97 : Route where
  edge := ![edge 0 4 (by decide), edge 0 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 0 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[1,4,6],168⟩, ⟨[2,4,6],168⟩, ⟨[0,3,5,7],43144⟩]
def down_p97 : Route where
  edge := ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 3 4 (by decide), edge 1 2 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,5],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,4,7],43144⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p97_order : Bounded p97 :=
  dichotomy 4 5 up_p97 down_p97
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p116 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43168⟩]
def up_p116 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[3,4,5,6,7],2860556288⟩]
def down_p116 : Route where
  edge := ![edge 3 4 (by decide), edge 0 1 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 0 1 (by decide), edge 2 4 (by decide)]
  gate := ![⟨[1,6],8⟩, ⟨[1,6],8⟩, ⟨[2,3,4],200⟩, ⟨[0,2,5],232⟩, ⟨[0,3,4,5,7],3364390912⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p116_order : Bounded p116 :=
  dichotomy 0 6 up_p116 down_p116
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def p140 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
def up_p140 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,3,4],168⟩, ⟨[2,3,5],168⟩, ⟨[1,4,6,7],43688⟩, ⟨[0,5,6,7],43688⟩]
def down_p140 : Route where
  edge := ![edge 0 4 (by decide), edge 0 3 (by decide), edge 1 2 (by decide), edge 3 4 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1],8⟩, ⟨[2,4,6],168⟩, ⟨[2,5,6],168⟩, ⟨[1,3,4,7],43688⟩, ⟨[0,3,5,7],43688⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem p140_order : Bounded p140 :=
  dichotomy 3 6 up_p140 down_p140
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
