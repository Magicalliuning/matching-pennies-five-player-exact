import TenF3Course00
import TenF3Course01
import TenF3Course02
import TenF3Course03
import TenF3Course04
import TenF3Course05
import TenF3Course06
import TenF3Course07
import TenF3Course08
import TenF3Course09
import TenF3Course10
import TenF3Course11
import TenF3Course12
import TenF3Course13
import TenF3Course14
import TenF3Course15
import TenF3Course16
import TenF3Course17
import TenF3Course18
import TenF3Course19
import TenF3Course20
import TenF3Course21

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (ten tenF3Extra present10)

def tenTagsClosedF3 : List ℕ := [14, 31, 34, 39, 733]

theorem tenF3Course14 : Ready ten present10 tenF3Extra 14 :=
  ready (done_append (done_append (done_append (done_append (done_append (done_append (done_append (done_append (done_append (tenF3Course14_0) tenF3Course14_750) tenF3Course14_1500) tenF3Course14_2250) tenF3Course14_3000) tenF3Course14_3750) tenF3Course14_4500) tenF3Course14_5250) tenF3Course14_6000) tenF3Course14_6750)

theorem tenF3Course31 : Ready ten present10 tenF3Extra 31 :=
  ready (done_append (tenF3Course31_0) tenF3Course31_750)

theorem tenF3Course34 : Ready ten present10 tenF3Extra 34 :=
  ready (done_append (done_append (done_append (tenF3Course34_0) tenF3Course34_750) tenF3Course34_1500) tenF3Course34_2250)

theorem tenF3Course39 : Ready ten present10 tenF3Extra 39 :=
  ready (tenF3Course39_0)

theorem tenF3Course733 : Ready ten present10 tenF3Extra 733 :=
  ready (done_append (done_append (done_append (done_append (tenF3Course733_0) tenF3Course733_750) tenF3Course733_1500) tenF3Course733_2250) tenF3Course733_3000)

theorem all_tenF3 : ∀ k ∈ tenTagsClosedF3, Ready ten present10 tenF3Extra k := by
  intro k hk
  simp only [tenTagsClosedF3, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact tenF3Course14
  · exact tenF3Course31
  · exact tenF3Course34
  · exact tenF3Course39
  · exact tenF3Course733

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
