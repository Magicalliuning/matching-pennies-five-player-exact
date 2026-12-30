import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def m157 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60136⟩]
def up_m157 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,3,4],224⟩, ⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],60136⟩]
def down_m157 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],60648⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m157_order : Bounded m157 :=
  dichotomy 1 5 up_m157 down_m157
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m174 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59584⟩]
def up_m174 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[3,5,6,7],59584⟩]
def down_m174 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],59584⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m174_order : Bounded m174 :=
  dichotomy 2 3 up_m174 down_m174
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m175 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60096⟩]
def up_m175 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],232⟩, ⟨[2,5,6,7],60096⟩]
def down_m175 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],232⟩, ⟨[1,2,5,7],60576⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m175_order : Bounded m175 :=
  dichotomy 1 6 up_m175 down_m175
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m178 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61152⟩]
def up_m178 : Route where
  edge := ![edge 1 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[1,3,4],224⟩, ⟨[0,2,5],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],61152⟩]
def down_m178 : Route where
  edge := ![edge 0 2 (by decide), edge 0 4 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[4,5,7],168⟩, ⟨[1,2,6,7],61152⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m178_order : Bounded m178 :=
  dichotomy 1 5 up_m178 down_m178
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m182 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],200⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],63720⟩]
def up_m182 : Route where
  edge := ![edge 0 1 (by decide), edge 0 3 (by decide), edge 0 2 (by decide), edge 1 4 (by decide), edge 3 4 (by decide), edge 2 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,3,6],168⟩, ⟨[2,5,6],232⟩, ⟨[1,4,7],200⟩, ⟨[3,4,5,7],52424⟩]
def down_m182 : Route where
  edge := ![edge 0 2 (by decide), edge 0 3 (by decide), edge 2 4 (by decide), edge 0 1 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,3],168⟩, ⟨[3,4,5],200⟩, ⟨[0,2,6],168⟩, ⟨[1,4,7],200⟩, ⟨[2,5,6,7],63720⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m182_order : Bounded m182 :=
  dichotomy 2 3 up_m182 down_m182
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

def m198 : List Gate :=
  [⟨[0,1,2],168⟩, ⟨[3,4,5],232⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[2,5,6,7],65408⟩]
def up_m198 : Route where
  edge := ![edge 0 1 (by decide), edge 0 1 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[0,1,2],168⟩, ⟨[0,1,3],168⟩, ⟨[3,4,5],232⟩, ⟨[4,6,7],248⟩, ⟨[2,5,6,7],65408⟩]
def down_m198 : Route where
  edge := ![edge 1 2 (by decide), edge 3 4 (by decide), edge 1 4 (by decide), edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 3 4 (by decide)]
  gate := ![⟨[3,4,5],232⟩, ⟨[0,2,6],168⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],248⟩, ⟨[1,2,5,7],65408⟩]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem m198_order : Bounded m198 :=
  dichotomy 1 6 up_m198 down_m198
    (by unfold legal; decide) (by unfold accepts Rule; decide)
    (by unfold legal; decide) (by unfold accepts Rule; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
