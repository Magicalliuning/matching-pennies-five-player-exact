import TenCourse00
import TenCourse01

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (ten tenExtra present10)

def tenTagsClosed19 : List ℕ := [42, 43, 51, 52, 116, 118, 127, 128, 146, 149, 751, 846, 855, 857, 1011, 1023, 2944, 2947, 3034]

theorem all_ten19 : ∀ k ∈ tenTagsClosed19, Ready ten present10 tenExtra k := by
  intro k hk
  simp only [tenTagsClosed19, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tenCourse42
  · exact tenCourse43
  · exact tenCourse51
  · exact tenCourse52
  · exact tenCourse116
  · exact tenCourse118
  · exact tenCourse127
  · exact tenCourse128
  · exact tenCourse146
  · exact tenCourse149
  · exact tenCourse751
  · exact tenCourse846
  · exact tenCourse855
  · exact tenCourse857
  · exact tenCourse1011
  · exact tenCourse1023
  · exact tenCourse2944
  · exact tenCourse2947
  · exact tenCourse3034

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
