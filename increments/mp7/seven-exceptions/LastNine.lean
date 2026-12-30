import SevenExceptions
import NineTags
import OrbitPay

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (nine nineExtra q19258 Can remaining_one present9)
noncomputable section

theorem last_of_eight {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h : ∃ U∈nineExtra, Pattern p t r nine U ∧ ¬Can nine U.rows) :
    Pattern p t r nine q19258 ∧ ¬Can nine q19258.rows := by
  obtain ⟨U,hU,hp,he⟩ := h
  rcases remaining_one hU with rfl|hu
  · exact ⟨hp,he⟩
  obtain ⟨c,hc,_,_⟩ := threshold_interval
  have hv := (seven_lower hc.1).lt_of_ne (fun e => hn (e ▸ hc))
  exact (hv.not_ge (escape_bound ht hr hp hu hc)).elim

theorem last_if_ready {p : Bias} {t : Tab} {w : ℝ} {r d : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (hd : internal r.valᶜ \ StrictPair.shared r p={d})
    (h : ∀ k,nineAllowed k=true → Ready nine present9 nineExtra k) :
    Pattern p t r nine q19258 ∧ ¬Can nine q19258.rows := by
  obtain ⟨D⟩ := frame_nine hr hd
  exact last_of_eight ht hr hn (remaining_pattern nine_spec nine_cover ht hr D h)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
