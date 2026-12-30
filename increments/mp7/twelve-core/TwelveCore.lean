import ElevenCore
import ElevenFreeBridge
import ElevenCertsG00
import ElevenCertsG01
import ElevenCertsG02
import ElevenCertsG03
import ElevenCertsG04
import ElevenCertsG05
import ElevenCertsG06
import ElevenCertsG07
import ElevenCertsG08
import ElevenCertsG09
import ElevenCertsG10
import ElevenCertsG11
import ElevenCertsG12
import ElevenCertsG13
import ElevenCertsG14
import ElevenCertsG15
import ElevenCertsG16
import ElevenCertsG17
import ElevenCertsG18
import ElevenCertsG19
import ElevenCertsG20
import ElevenCertsG21

/-! Complete elimination of all 22 surviving 11-edge no-leaf seven-player graphs
(`G00..G21`, including all 4 tip-free `3333334` graphs `G00..G03`), proving that
any least-support seven-player optimum beating the optimized benchmark either has
at least 12 live dice (with no leaves and terminal signed pairs) or lies in the
11-edge `K₅` isolated-pair branch (`DenseFive.Critical p t ten DenseFive.tenTags`). -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenGraph
open BinaryReduction BinaryReduction.Rigidity Wire
noncomputable section

theorem eleven_noleaf_impossible {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11) (hs : short p = ∅) : False := by
  obtain ⟨x0, hx0, hroot⟩ := root_exists
  have hv := (seven_lower (exact_max hx0 hroot).1).lt_of_ne
    (fun h => hn (h ▸ exact_max hx0 hroot))
  have hcond := ElevenGraph.conditions ht hn h11 hs
  obtain ⟨g, ⟨F⟩⟩ := hcond.classify
  fin_cases g
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 0 F
      ElevenCertsG00.auts ElevenCertsG00.auts_ok
      ElevenCertsG00.allEntries ElevenCertsG00.allEntries_ok ElevenCertsG00.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 1 F
      ElevenCertsG01.auts ElevenCertsG01.auts_ok
      ElevenCertsG01.allEntries ElevenCertsG01.allEntries_ok ElevenCertsG01.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 2 F
      ElevenCertsG02.auts ElevenCertsG02.auts_ok
      ElevenCertsG02.allEntries ElevenCertsG02.allEntries_ok ElevenCertsG02.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 3 F
      ElevenCertsG03.auts ElevenCertsG03.auts_ok
      ElevenCertsG03.allEntries ElevenCertsG03.allEntries_ok ElevenCertsG03.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 4 F
      ElevenCertsG04.auts ElevenCertsG04.auts_ok
      ElevenCertsG04.allEntries ElevenCertsG04.allEntries_ok ElevenCertsG04.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 5 F
      ElevenCertsG05.auts ElevenCertsG05.auts_ok
      ElevenCertsG05.allEntries ElevenCertsG05.allEntries_ok ElevenCertsG05.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 6 F
      ElevenCertsG06.auts ElevenCertsG06.auts_ok
      ElevenCertsG06.allEntries ElevenCertsG06.allEntries_ok ElevenCertsG06.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 7 F
      ElevenCertsG07.auts ElevenCertsG07.auts_ok
      ElevenCertsG07.allEntries ElevenCertsG07.allEntries_ok ElevenCertsG07.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 8 F
      ElevenCertsG08.auts ElevenCertsG08.auts_ok
      ElevenCertsG08.allEntries ElevenCertsG08.allEntries_ok ElevenCertsG08.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 9 F
      ElevenCertsG09.auts ElevenCertsG09.auts_ok
      ElevenCertsG09.allEntries ElevenCertsG09.allEntries_ok ElevenCertsG09.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 10 F
      ElevenCertsG10.auts ElevenCertsG10.auts_ok
      ElevenCertsG10.allEntries ElevenCertsG10.allEntries_ok ElevenCertsG10.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 11 F
      ElevenCertsG11.auts ElevenCertsG11.auts_ok
      ElevenCertsG11.allEntries ElevenCertsG11.allEntries_ok ElevenCertsG11.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 12 F
      ElevenCertsG12.auts ElevenCertsG12.auts_ok
      ElevenCertsG12.allEntries ElevenCertsG12.allEntries_ok ElevenCertsG12.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 13 F
      ElevenCertsG13.auts ElevenCertsG13.auts_ok
      ElevenCertsG13.allEntries ElevenCertsG13.allEntries_ok ElevenCertsG13.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 14 F
      ElevenCertsG14.auts ElevenCertsG14.auts_ok
      ElevenCertsG14.allEntries ElevenCertsG14.allEntries_ok ElevenCertsG14.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 15 F
      ElevenCertsG15.auts ElevenCertsG15.auts_ok
      ElevenCertsG15.allEntries ElevenCertsG15.allEntries_ok ElevenCertsG15.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 16 F
      ElevenCertsG16.auts ElevenCertsG16.auts_ok
      ElevenCertsG16.allEntries ElevenCertsG16.allEntries_ok ElevenCertsG16.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 17 F
      ElevenCertsG17.auts ElevenCertsG17.auts_ok
      ElevenCertsG17.allEntries ElevenCertsG17.allEntries_ok ElevenCertsG17.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 18 F
      ElevenCertsG18.auts ElevenCertsG18.auts_ok
      ElevenCertsG18.allEntries ElevenCertsG18.allEntries_ok ElevenCertsG18.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 19 F
      ElevenCertsG19.auts ElevenCertsG19.auts_ok
      ElevenCertsG19.allEntries ElevenCertsG19.allEntries_ok ElevenCertsG19.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 20 F
      ElevenCertsG20.auts ElevenCertsG20.auts_ok
      ElevenCertsG20.allEntries ElevenCertsG20.allEntries_ok ElevenCertsG20.codesCovered_ok
  · exact ElevenFreeBridge.refute_graph ht hx0 hroot hv 21 F
      ElevenCertsG21.auts ElevenCertsG21.auts_ok
      ElevenCertsG21.allEntries ElevenCertsG21.allEntries_ok ElevenCertsG21.codesCovered_ok

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenGraph

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Twelve
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (ten)
noncomputable section

def TwelveCases (p : Bias) (t : Tab) :=
  (12 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    ((live p).card = 11 ∧ DenseFive.Critical p t ten DenseFive.tenTags)

theorem twelve_cases {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : TwelveCases p t := by
  rcases Eleven.eleven_cases ht hn with ⟨h11, hs, hterm⟩ | ⟨h11, hcrit⟩
  · refine .inl ⟨?_, hs, hterm⟩
    by_contra hlt
    have heq : (live p).card = 11 := by omega
    exact ElevenGraph.eleven_noleaf_impossible ht hn heq hs
  · exact .inr ⟨h11, hcrit⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Twelve

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

def TwelveCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 11 ≤ (live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧ DenseFive.Filtered p (table g) ∧
    DenseFive.FinalCases p (table g) ∧ Eleven.ElevenCases p (table g) ∧
    Twelve.TwelveCases p (table g) ∧
    32768 * (headPoly p (table g)) ^ 4 ≤ 1 ∧ headScore 2 j (pairBias j) < headPoly p (table g)

theorem twelve_iff {j : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j) :
    TwelveCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j) < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p, g, w, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩
    exact lift ⟨p, g, w, hn.1.1, hg⟩
  rintro ⟨f, hf, hh⟩
  have hv : headScore 2 j (pairBias j) < value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f, hf, rfl⟩)
  have hn : ¬IsGreatest (groupPairsValues 2) (value 7) :=
    fun h => hv.ne ((exact_max hj he).unique h)
  obtain ⟨p, t, w, H⟩ := least_exists
  obtain ⟨g, hg⟩ := decode H.admissible
  have h0 : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  refine ⟨p, g, w, ?_⟩
  rw [hg, H.balancedH]
  exact ⟨screened H hj he hv, (Pool.allCuts_iff h0).mpr (Pool.necessary p t), arms H,
    Clash.guards H, TipPair.bounds H, StrictPair.screen H (wide_cuts H hj he hv),
    TenCore.branch H hn, Eleven.eleven_live H hn, Sync.necessary H, DenseFive.remainder H hn,
    DenseFive.filtered H hn, DenseFive.final_cases H hn, Eleven.eleven_cases H hn,
    Twelve.twelve_cases H hn, value_half, hv⟩

theorem seven_twelve_iff :
    IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0 : ℝ) 1, rootEq j ∧ TwelveCounter j := by
  rw [seven_eleven_iff]
  apply not_congr
  constructor
  · rintro ⟨j, hj, he, hc⟩
    exact ⟨j, hj, he, (twelve_iff hj he).mpr ((eleven_iff hj he).mp hc)⟩
  rintro ⟨j, hj, he, hc⟩
  exact ⟨j, hj, he, (eleven_iff hj he).mpr ((twelve_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
