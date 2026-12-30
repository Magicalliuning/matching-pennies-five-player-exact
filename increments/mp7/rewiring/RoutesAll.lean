import RoutesPath1
import RoutesPath2
import RoutesPath3
import RoutesMatching1
import RoutesMatching2
import RoutesMatching3
import RoutesMatching4
import RoutesMatching5
import RoutesMatching6

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight

def pathCases : List (List Gate) := [p13, p20, p24, p33, p43, p46, p55, p144, p181, p192, p206, p217, p234, p242, p266, p290, p361, p398]

theorem path_all : ∀ G∈pathCases, Bounded G := by
  intro G h
  simp only [pathCases,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p13_rewired
  · exact p20_rewired
  · exact p24_rewired
  · exact p33_rewired
  · exact p43_rewired
  · exact p46_rewired
  · exact p55_rewired
  · exact p144_rewired
  · exact p181_rewired
  · exact p192_rewired
  · exact p206_rewired
  · exact p217_rewired
  · exact p234_rewired
  · exact p242_rewired
  · exact p266_rewired
  · exact p290_rewired
  · exact p361_rewired
  · exact p398_rewired


def matchingCases : List (List Gate) := [m38, m108, m124, m126, m212, m222, m233, m264, m292, m312, m314, m338, m353, m387, m419, m420, m422, m434, m497, m509, m522, m524, m539, m540, m556, m560, m574, m585, m589, m623, m647, m663, m703, m712, m739, m744]

theorem matching_all : ∀ G∈matchingCases, Bounded G := by
  intro G h
  simp only [matchingCases,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m38_rewired
  · exact m108_rewired
  · exact m124_rewired
  · exact m126_rewired
  · exact m212_rewired
  · exact m222_rewired
  · exact m233_rewired
  · exact m264_rewired
  · exact m292_rewired
  · exact m312_rewired
  · exact m314_rewired
  · exact m338_rewired
  · exact m353_rewired
  · exact m387_rewired
  · exact m419_rewired
  · exact m420_rewired
  · exact m422_rewired
  · exact m434_rewired
  · exact m497_rewired
  · exact m509_rewired
  · exact m522_rewired
  · exact m524_rewired
  · exact m539_rewired
  · exact m540_rewired
  · exact m556_rewired
  · exact m560_rewired
  · exact m574_rewired
  · exact m585_rewired
  · exact m589_rewired
  · exact m623_rewired
  · exact m647_rewired
  · exact m663_rewired
  · exact m703_rewired
  · exact m712_rewired
  · exact m739_rewired
  · exact m744_rewired

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
