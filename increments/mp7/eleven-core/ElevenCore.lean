import NineFinal
import TenNoLeaf

/-! Combining the complete elimination of `K₅ - e` (`NineFinal`) and the
10-edge no-leaf graph (`TenNoLeaf`) proves that any least-support seven-player
optimum beating the optimized benchmark requires at least 11 live dice. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Eleven
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (ten)
noncomputable section

theorem eleven_live {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : 11 ≤ (live p).card := by
  have h10 : 10 ≤ (live p).card := (TenCore.ten ht hn).2
  rcases DenseFive.final_cases ht hn with ⟨hs, _⟩ | ⟨h11, _⟩
  · by_contra hlt
    have heq : (live p).card = 10 := by omega
    exact TenGraph.ten_noleaf_impossible ht hn heq hs
  · omega

def ElevenCases (p : Bias) (t : Tab) :=
  (11 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    ((live p).card = 11 ∧ DenseFive.Critical p t ten DenseFive.tenTags)

theorem eleven_cases {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : ElevenCases p t := by
  rcases DenseFive.final_cases ht hn with ⟨hs, hterm⟩ | ⟨h11, hcrit⟩
  · exact .inl ⟨eleven_live ht hn, hs, hterm⟩
  · exact .inr ⟨h11, hcrit⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Eleven

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

def ElevenCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 11 ≤ (live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧ DenseFive.Filtered p (table g) ∧
    DenseFive.FinalCases p (table g) ∧ Eleven.ElevenCases p (table g) ∧
    32768 * (headPoly p (table g)) ^ 4 ≤ 1 ∧ headScore 2 j (pairBias j) < headPoly p (table g)

theorem eleven_iff {j : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j) :
    ElevenCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j) < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p, g, w, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩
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
    DenseFive.filtered H hn, DenseFive.final_cases H hn, Eleven.eleven_cases H hn, value_half, hv⟩

theorem seven_eleven_iff :
    IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0 : ℝ) 1, rootEq j ∧ ElevenCounter j := by
  rw [seven_course_iff]
  apply not_congr
  constructor
  · rintro ⟨j, hj, he, hc⟩
    exact ⟨j, hj, he, (eleven_iff hj he).mpr ((course_iff hj he).mp hc)⟩
  rintro ⟨j, hj, he, hc⟩
  exact ⟨j, hj, he, (course_iff hj he).mpr ((eleven_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
