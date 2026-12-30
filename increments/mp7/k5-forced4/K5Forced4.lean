import TwelveCore
import TenCourseAll
import TenSWAR8947
import TenSWAR9662
import TenSWAR9666
import TenSWAR9667
import TenSWAR9668
import TenSWAR9673
import TenSWAR9710

/-! Complete elimination of 19 of the 30 `K₅` forced-colour classes (`DenseFive.tenTagsClosed19`:
all 17 classes with at least 4 forced edges plus the 2 zero-star 3-forced-edge classes `42, 51`).
Combines:
- The 19-class combinatorial orbit-routing cover (`TenCourseAll.all_ten19`), reducing all 3,611
  local gate tables to `1,510` covered orbits plus the 12 explicit star tuples in `tenExtra`;
- The 5 flexible-order combinatorial proofs (`t9474_can`, `t9476_can`, `t9643_can`, `t9674_can`,
  `t9714_can` in `TenExtra`);
- The 7 pure-kernel 10D hybrid SWAR Bernstein + SOS + telescopic `K₃+K₂` boundary-face
  refutations (`TenSWAR8947`, `TenSWAR9662`, `TenSWAR9666`, `TenSWAR9667`, `TenSWAR9668`,
  `TenSWAR9673`, `TenSWAR9710`), leaving only the 11 remaining `f ≤ 3` `K₅` classes `tenTagsRem`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.K5Forced4
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (ten tenExtra t8947 t9474 t9476 t9643 t9662 t9666 t9667 t9668 t9673 t9674 t9710 t9714
  t9474_can t9476_can t9643_can t9674_can t9714_can Can)
open Bundles.Profile (turn)
open DenseFive
noncomputable section

/-- The 11 remaining `K₅` forced-colour classes (`f ≤ 3` forced edges) after eliminating all 19
classes in `DenseFive.tenTagsClosed19`. -/
def tenTagsRem : List ℕ := [0, 1, 4, 5, 14, 30, 31, 33, 34, 39, 733]

private lemma tenTags_partition :
    ∀ k ∈ tenTags, k ∈ tenTagsRem ∨ k ∈ tenTagsClosed19 := by decide

theorem ten_forced4_refine {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hcrit : Critical p t ten tenTags) :
    Critical p t ten tenTagsRem := by
  obtain ⟨r, hr, D, c, k, hk_mem, hpaint, R, hR_cand, hSigned, hListed, hNotCan⟩ := hcrit
  rcases tenTags_partition k hk_mem with hrem | hcl
  · exact ⟨r, hr, D, c, k, hrem, hpaint, R, hR_cand, hSigned, hListed, hNotCan⟩
  · exfalso
    obtain ⟨R', hStored, hCfg, hSigned'⟩ := fixed_data ht D c
    have hNotCan' : ¬Can ten R' := signed_cannot ht (decoded ht hr) hSigned'
    rw [hpaint] at hCfg
    obtain ⟨U, hU, σ, b, hb⟩ := (all_ten19 k hcl R' hStored hCfg).resolve_left hNotCan'
    have hP : Pattern p t r ten U := by
      refine ⟨D, c, σ, b, ?_, ?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp (hb.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))).2
      · intro s x hx
        exact hb.2 _ _ (hSigned' (turn c s) (invert c x) (side_iff.mpr hx))
    have hNC : ¬Can ten U.rows := fun h => hNotCan' (Bundles.Masks.reuse hb h)
    simp only [tenExtra, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact TenSWAR8947.t8947_impossible ht hr hn h11 hP
    · exact hNC t9474_can
    · exact hNC t9476_can
    · exact hNC t9643_can
    · exact TenSWAR9662.t9662_impossible ht hr hn h11 hP
    · exact TenSWAR9666.t9666_impossible ht hr hn h11 hP
    · exact TenSWAR9667.t9667_impossible ht hr hn h11 hP
    · exact TenSWAR9668.t9668_impossible ht hr hn h11 hP
    · exact TenSWAR9673.t9673_impossible ht hr hn h11 hP
    · exact hNC t9674_can
    · exact TenSWAR9710.t9710_impossible ht hr hn h11 hP
    · exact hNC t9714_can

def K5Forced4Cases (p : Bias) (t : Tab) :=
  (12 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    ((live p).card = 11 ∧ Critical p t ten tenTagsRem)

theorem k5_forced4_cases {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : K5Forced4Cases p t := by
  rcases Twelve.twelve_cases ht hn with h12 | ⟨h11, hcrit⟩
  · exact .inl h12
  · exact .inr ⟨h11, ten_forced4_refine ht hn h11 hcrit⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.K5Forced4

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

def K5Forced4Counter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 11 ≤ (live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧ DenseFive.Filtered p (table g) ∧
    DenseFive.FinalCases p (table g) ∧ Eleven.ElevenCases p (table g) ∧
    Twelve.TwelveCases p (table g) ∧ K5Forced4.K5Forced4Cases p (table g) ∧
    32768 * (headPoly p (table g)) ^ 4 ≤ 1 ∧ headScore 2 j (pairBias j) < headPoly p (table g)

theorem k5_forced4_iff {j : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j) :
    K5Forced4Counter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j) < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p, g, w, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩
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
    Twelve.twelve_cases H hn, K5Forced4.k5_forced4_cases H hn, value_half, hv⟩

theorem seven_k5_forced4_iff :
    IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0 : ℝ) 1, rootEq j ∧ K5Forced4Counter j := by
  rw [seven_twelve_iff]
  apply not_congr
  constructor
  · rintro ⟨j, hj, he, hc⟩
    exact ⟨j, hj, he, (k5_forced4_iff hj he).mpr ((twelve_iff hj he).mp hc)⟩
  rintro ⟨j, hj, he, hc⟩
  exact ⟨j, hj, he, (twelve_iff hj he).mpr ((k5_forced4_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
