import BoxFour
import CellList

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def extra := [p0,p4,p295,m0]
def extended := extra ++ boards

theorem extended_size : extended.length=270 := by
  rw [extended,List.length_append,sizes.2.2]
  rfl

theorem extras (G : List Gate) (h : G∈extra) : Bounded G := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact p0_box
  · exact p4_box
  · exact p295_box
  exact m0_box

theorem extended_safe (G : List Gate) (h : G∈extended) : Bounded G :=
  (List.mem_append.mp h).elim (extras G) (certified G)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem extended_distinct : extended.Nodup := by
  apply List.Nodup.of_map rowCode
  decide

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
