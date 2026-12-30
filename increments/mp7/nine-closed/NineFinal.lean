import NineCourseAll
import LastNine
import Q19258Order
import LabelWitness

/-! Complete elimination of the five-player nine-edge core (`K₅ - e` plus isolated pair).
After `NineCourseAll` covers all 62 forced-colour signatures and `SevenExceptions` +
`Q19258Order` exclude all 8 remaining core tuples, no least-support optimum beating the
candidate can lie in the `K₅ - e` branch. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (nine ten q19258 Can)
noncomputable section

theorem omit_one_impossible {p : Bias} {t : Tab} {w : ℝ} {r d : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (hd : internal r.valᶜ \ StrictPair.shared r p = {d}) : False :=
  q19258_impossible ht hr (last_if_ready ht hr hn hd all_nine).1

def FinalCases (p : Bias) (t : Tab) :=
  (Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    (live p).card = 11 ∧ Critical p t ten tenTags

theorem final_cases {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : FinalCases p t := by
  rcases TenCore.branch ht hn with hp | hd
  · right
    obtain ⟨r, hr, _, h⟩ := TenCore.paired_shapes hp
    rcases h with ⟨_, d, hh⟩ | ⟨h11, hh⟩
    · exact (omit_one_impossible ht hr hn hh).elim
    obtain ⟨D⟩ := frame_ten hr hh
    exact ⟨h11, from_list ten_spec ten_cover ht hr D⟩
  exact .inl hd.2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

/-- All tests use the supplied table, biases, multiplier and threshold root.
No evaluation of the optimal game value is needed to check a witness. -/
def CourseCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 10 ≤ (live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧ DenseFive.Filtered p (table g) ∧
    DenseFive.FinalCases p (table g) ∧
    32768 * (headPoly p (table g)) ^ 4 ≤ 1 ∧ headScore 2 j (pairBias j) < headPoly p (table g)

theorem course_iff {j : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j) :
    CourseCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j) < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p, g, w, hn, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩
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
    TenCore.branch H hn, (ten H hn).2, Sync.necessary H, DenseFive.remainder H hn, DenseFive.filtered H hn,
    DenseFive.final_cases H hn, value_half, hv⟩

theorem seven_course_iff :
    IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0 : ℝ) 1, rootEq j ∧ CourseCounter j := by
  rw [seven_tag_iff]
  apply not_congr
  constructor
  · rintro ⟨j, hj, he, hc⟩
    exact ⟨j, hj, he, (course_iff hj he).mpr ((tag_iff hj he).mp hc)⟩
  rintro ⟨j, hj, he, hc⟩
  exact ⟨j, hj, he, (tag_iff hj he).mpr ((course_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
