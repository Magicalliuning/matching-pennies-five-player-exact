import BoxCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def p0 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],128⟩, ⟨[2,5,6],128⟩, ⟨[0,3,5,7],32768⟩, ⟨[1,4,6,7],32768⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 13000000 in
theorem p0_box : Bounded p0 :=
  by_square ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
    ⟨0,4,1,3,by decide,by decide,by decide,by decide,by decide,by decide⟩ true
    (by unfold visible; decide) (by unfold fourTest; decide)

def p4 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],128⟩, ⟨[2,5,6],168⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],34944⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 13000000 in
theorem p4_box : Bounded p4 :=
  by_square ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
    ⟨0,4,1,3,by decide,by decide,by decide,by decide,by decide,by decide⟩ true
    (by unfold visible; decide) (by unfold fourTest; decide)

def p295 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],254⟩, ⟨[2,5,6],254⟩, ⟨[0,3,5,7],43688⟩, ⟨[1,4,6,7],43688⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 13000000 in
theorem p295_box : Bounded p295 :=
  by_square ![edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 3 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
    ⟨3,6,4,5,by decide,by decide,by decide,by decide,by decide,by decide⟩ false
    (by unfold visible; decide) (by unfold fourTest; decide)

def m0 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],128⟩, ⟨[0,3,6],128⟩, ⟨[1,4,7],128⟩, ⟨[2,5,6,7],32768⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 13000000 in
theorem m0_box : Bounded m0 :=
  by_square ![edge 0 2 (by decide), edge 0 3 (by decide), edge 0 4 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 1 4 (by decide), edge 2 4 (by decide), edge 3 4 (by decide)]
    ⟨0,4,1,3,by decide,by decide,by decide,by decide,by decide,by decide⟩ true
    (by unfold visible; decide) (by unfold fourTest; decide)

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
