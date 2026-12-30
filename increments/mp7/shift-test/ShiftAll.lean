import ShiftPath1
import ShiftPath2
import ShiftPath3
import ShiftPath4
import ShiftMatching1
import ShiftMatching2
import ShiftMatching3
import ShiftMatching4
import ShiftMatching5
import ShiftMatching6
import ShiftMatching7
import ShiftMatching8
import ShiftMatching9
import ShiftMatching10
import ShiftMatching11
import ShiftMatching12
import ShiftMatching13
import ShiftMatching14

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
def pathShift : List (List Gate) := [p37, p58, p62, p97, p116, p140, p193, p255, p277, p280, p283, p286, p320, p325, p332, p365, p379, p387, p388, p391]

theorem pathShift0 : ∀ G∈[p37, p58, p62, p97, p116, p140, p193, p255, p277, p280, p283, p286, p320, p325, p332, p365, p379, p387], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p37_order
  · exact p58_order
  · exact p62_order
  · exact p97_order
  · exact p116_order
  · exact p140_order
  · exact p193_order
  · exact p255_order
  · exact p277_order
  · exact p280_order
  · exact p283_order
  · exact p286_order
  · exact p320_order
  · exact p325_order
  · exact p332_order
  · exact p365_order
  · exact p379_order
  · exact p387_order

theorem pathShift18 : ∀ G∈[p388, p391], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact p388_order
  · exact p391_order

theorem pathShiftAll : ∀ G∈pathShift, Bounded G := by
  intro G h
  rw [show pathShift = [p37, p58, p62, p97, p116, p140, p193, p255, p277, p280, p283, p286, p320, p325, p332, p365, p379, p387] ++ [p388, p391] from rfl] at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · exact pathShift0 G h
  · exact pathShift18 G h

def matchingShift : List (List Gate) := [m56, m68, m76, m79, m96, m105, m106, m109, m110, m125, m138, m141, m157, m174, m175, m178, m182, m198, m202, m203, m204, m205, m206, m207, m208, m209, m210, m211, m213, m226, m227, m230, m231, m232, m234, m235, m236, m237, m238, m258, m265, m269, m278, m288, m290, m309, m310, m334, m335, m336, m375, m384, m396, m400, m413, m416, m435, m458, m459, m467, m472, m506, m508, m521, m523, m535, m557, m576, m584, m586, m587, m594, m598, m599, m622, m624, m632, m665, m692, m743, m763]

theorem matchingShift0 : ∀ G∈[m56, m68, m76, m79, m96, m105, m106, m109, m110, m125, m138, m141, m157, m174, m175, m178, m182, m198], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m56_order
  · exact m68_order
  · exact m76_order
  · exact m79_order
  · exact m96_order
  · exact m105_order
  · exact m106_order
  · exact m109_order
  · exact m110_order
  · exact m125_order
  · exact m138_order
  · exact m141_order
  · exact m157_order
  · exact m174_order
  · exact m175_order
  · exact m178_order
  · exact m182_order
  · exact m198_order

theorem matchingShift18 : ∀ G∈[m202, m203, m204, m205, m206, m207, m208, m209, m210, m211, m213, m226, m227, m230, m231, m232, m234, m235], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m202_order
  · exact m203_order
  · exact m204_order
  · exact m205_order
  · exact m206_order
  · exact m207_order
  · exact m208_order
  · exact m209_order
  · exact m210_order
  · exact m211_order
  · exact m213_order
  · exact m226_order
  · exact m227_order
  · exact m230_order
  · exact m231_order
  · exact m232_order
  · exact m234_order
  · exact m235_order

theorem matchingShift36 : ∀ G∈[m236, m237, m238, m258, m265, m269, m278, m288, m290, m309, m310, m334, m335, m336, m375, m384, m396, m400], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m236_order
  · exact m237_order
  · exact m238_order
  · exact m258_order
  · exact m265_order
  · exact m269_order
  · exact m278_order
  · exact m288_order
  · exact m290_order
  · exact m309_order
  · exact m310_order
  · exact m334_order
  · exact m335_order
  · exact m336_order
  · exact m375_order
  · exact m384_order
  · exact m396_order
  · exact m400_order

theorem matchingShift54 : ∀ G∈[m413, m416, m435, m458, m459, m467, m472, m506, m508, m521, m523, m535, m557, m576, m584, m586, m587, m594], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m413_order
  · exact m416_order
  · exact m435_order
  · exact m458_order
  · exact m459_order
  · exact m467_order
  · exact m472_order
  · exact m506_order
  · exact m508_order
  · exact m521_order
  · exact m523_order
  · exact m535_order
  · exact m557_order
  · exact m576_order
  · exact m584_order
  · exact m586_order
  · exact m587_order
  · exact m594_order

theorem matchingShift72 : ∀ G∈[m598, m599, m622, m624, m632, m665, m692, m743, m763], Bounded G := by
  intro G h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m598_order
  · exact m599_order
  · exact m622_order
  · exact m624_order
  · exact m632_order
  · exact m665_order
  · exact m692_order
  · exact m743_order
  · exact m763_order

theorem matchingShiftAll : ∀ G∈matchingShift, Bounded G := by
  intro G h
  rw [show matchingShift = [m56, m68, m76, m79, m96, m105, m106, m109, m110, m125, m138, m141, m157, m174, m175, m178, m182, m198] ++ [m202, m203, m204, m205, m206, m207, m208, m209, m210, m211, m213, m226, m227, m230, m231, m232, m234, m235] ++ [m236, m237, m238, m258, m265, m269, m278, m288, m290, m309, m310, m334, m335, m336, m375, m384, m396, m400] ++ [m413, m416, m435, m458, m459, m467, m472, m506, m508, m521, m523, m535, m557, m576, m584, m586, m587, m594] ++ [m598, m599, m622, m624, m632, m665, m692, m743, m763] from rfl] at h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h
  · exact matchingShift0 G h
  · exact matchingShift18 G h
  · exact matchingShift36 G h
  · exact matchingShift54 G h
  · exact matchingShift72 G h

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
