import CellPath1
import CellPath2
import CellPath3
import CellPath4
import CellPath5
import CellPath6
import CellPath7
import CellMatching1
import CellMatching2
import CellMatching3
import CellMatching4
import CellMatching5
import CellMatching6
import CellMatching7
import CellMatching8
import CellMatching9
import CellMatching10
import CellMatching11
import CellMatching12
import CellMatching13

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open Cell (reduce)
def pathCells : List (List Gate) := [p80, p107, p111, p123, p146, p148, p156, p158, p164, p165, p170, p171, p172, p179, p180, p182, p183, p184, p186, p187, p191, p196, p198, p199, p200, p211, p212, p238, p243, p262, p263, p269, p289, p291, p305, p317, p348, p354]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem pathCellsAll : ∀ G∈pathCells, Bounded G := by
  intro G h
  simp only [pathCells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p80_cells
  · exact p107_cells
  · exact p111_cells
  · exact p123_cells
  · exact p146_cells
  · exact p148_cells
  · exact p156_cells
  · exact p158_cells
  · exact p164_cells
  · exact p165_cells
  · exact p170_cells
  · exact p171_cells
  · exact p172_cells
  · exact p179_cells
  · exact p180_cells
  · exact p182_cells
  · exact p183_cells
  · exact p184_cells
  · exact p186_cells
  · exact p187_cells
  · exact p191_cells
  · exact p196_cells
  · exact p198_cells
  · exact p199_cells
  · exact p200_cells
  · exact p211_cells
  · exact p212_cells
  · exact p238_cells
  · exact p243_cells
  · exact p262_cells
  · exact p263_cells
  · exact p269_cells
  · exact p289_cells
  · exact p291_cells
  · exact p305_cells
  · exact p317_cells
  · exact p348_cells
  · exact p354_cells

def matchingCells : List (List Gate) := [m7, m22, m39, m62, m67, m82, m92, m94, m107, m123, m140, m150, m155, m158, m168, m169, m176, m177, m221, m223, m228, m229, m259, m261, m266, m267, m268, m326, m327, m337, m341, m355, m367, m380, m381, m382, m385, m386, m388, m389, m398, m399, m401, m402, m414, m415, m417, m418, m421, m424, m451, m452, m453, m460, m461, m462, m463, m474, m510, m559, m561, m573, m575, m595, m600, m601, m633, m646, m648, m662, m664, m693, m705]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem matchingCellsAll : ∀ G∈matchingCells, Bounded G := by
  intro G h
  simp only [matchingCells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m7_cells
  · exact m22_cells
  · exact m39_cells
  · exact m62_cells
  · exact m67_cells
  · exact m82_cells
  · exact m92_cells
  · exact m94_cells
  · exact m107_cells
  · exact m123_cells
  · exact m140_cells
  · exact m150_cells
  · exact m155_cells
  · exact m158_cells
  · exact m168_cells
  · exact m169_cells
  · exact m176_cells
  · exact m177_cells
  · exact m221_cells
  · exact m223_cells
  · exact m228_cells
  · exact m229_cells
  · exact m259_cells
  · exact m261_cells
  · exact m266_cells
  · exact m267_cells
  · exact m268_cells
  · exact m326_cells
  · exact m327_cells
  · exact m337_cells
  · exact m341_cells
  · exact m355_cells
  · exact m367_cells
  · exact m380_cells
  · exact m381_cells
  · exact m382_cells
  · exact m385_cells
  · exact m386_cells
  · exact m388_cells
  · exact m389_cells
  · exact m398_cells
  · exact m399_cells
  · exact m401_cells
  · exact m402_cells
  · exact m414_cells
  · exact m415_cells
  · exact m417_cells
  · exact m418_cells
  · exact m421_cells
  · exact m424_cells
  · exact m451_cells
  · exact m452_cells
  · exact m453_cells
  · exact m460_cells
  · exact m461_cells
  · exact m462_cells
  · exact m463_cells
  · exact m474_cells
  · exact m510_cells
  · exact m559_cells
  · exact m561_cells
  · exact m573_cells
  · exact m575_cells
  · exact m595_cells
  · exact m600_cells
  · exact m601_cells
  · exact m633_cells
  · exact m646_cells
  · exact m648_cells
  · exact m662_cells
  · exact m664_cells
  · exact m693_cells
  · exact m705_cells

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
