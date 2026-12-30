import BundleEight

/-! Seven concrete gate tuples. Each rule uses its listed input
coordinates in increasing order. The first six boards use K5 with
(0,1),(0,2) missing. The seventh omits (0,1),(2,3). -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def p144 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43648⟩]
def p144W : Witness :=
  ⟨true, ⟨[2,5,6],232⟩, ⟨[0],2⟩, ⟨[1],2⟩, ⟨[3,4,7],168⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p144_bound : Bounded p144 :=
  sound (v:=p144W) (by unfold disjoint; decide) (by unfold check; decide)

def p181 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43648⟩]
def p181W : Witness :=
  ⟨true, ⟨[2,3,4],234⟩, ⟨[0],2⟩, ⟨[1],2⟩, ⟨[5,6,7],248⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p181_bound : Bounded p181 :=
  sound (v:=p181W) (by unfold disjoint; decide) (by unfold check; decide)

def p206 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],234⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43648⟩]
def p206W : Witness :=
  ⟨true, ⟨[2,5,6],234⟩, ⟨[0],2⟩, ⟨[1],2⟩, ⟨[3,4,7],168⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p206_bound : Bounded p206 :=
  sound (v:=p206W) (by unfold disjoint; decide) (by unfold check; decide)

def p217 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],232⟩, ⟨[2,5,6],232⟩, ⟨[0,3,5,7],43648⟩, ⟨[1,4,6,7],43648⟩]
def p217W : Witness :=
  ⟨true, ⟨[2,3,4],232⟩, ⟨[0],2⟩, ⟨[1],2⟩, ⟨[5,6,7],232⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p217_bound : Bounded p217 :=
  sound (v:=p217W) (by unfold disjoint; decide) (by unfold check; decide)

def p266 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],200⟩, ⟨[2,5,6],236⟩, ⟨[0,3,5,7],34944⟩, ⟨[1,4,6,7],43648⟩]
def p266W : Witness :=
  ⟨true, ⟨[2,5,6],236⟩, ⟨[0],2⟩, ⟨[1],2⟩, ⟨[3,4,7],168⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p266_bound : Bounded p266 :=
  sound (v:=p266W) (by unfold disjoint; decide) (by unfold check; decide)

def p398 : List Gate :=
  [⟨[0,1],8⟩, ⟨[2,3,4],234⟩, ⟨[2,5,6],254⟩, ⟨[0,3,5,7],43168⟩, ⟨[1,4,6,7],43168⟩]
def p398W : Witness :=
  ⟨false, ⟨[0,1],7⟩, ⟨[3,4],7⟩, ⟨[5,6],1⟩, ⟨[2,7],5⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem p398_bound : Bounded p398 :=
  sound (v:=p398W) (by unfold disjoint; decide) (by unfold check; decide)

def m497 : List Gate :=
  [⟨[0,1,2],128⟩, ⟨[3,4,5],234⟩, ⟨[0,3,6],168⟩, ⟨[1,4,7],168⟩, ⟨[2,5,6,7],43144⟩]
def m497W : Witness :=
  ⟨false, ⟨[1,4,7],87⟩, ⟨[3],1⟩, ⟨[2,5],7⟩, ⟨[0,6],7⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem m497_bound : Bounded m497 :=
  sound (v:=m497W) (by unfold disjoint; decide) (by unfold check; decide)

theorem seven_tests : ∀ G∈[p144, p181, p206, p217, p266, p398, m497], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p144_bound
  · exact p181_bound
  · exact p206_bound
  · exact p217_bound
  · exact p266_bound
  · exact p398_bound
  · exact m497_bound

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
