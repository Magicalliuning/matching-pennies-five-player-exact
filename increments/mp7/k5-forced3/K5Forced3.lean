import K5Forced4
import TenF3CourseAll
import TenF3Comb
import TenF3SWAR0
import TenF3SWAR55
import TenF3SWAR57
import TenF3SWAR64
import TenF3SWAR250
import TenF3SWAR515
import TenF3SWAR3760
import TenF3SWAR3840
import TenF3SWAR3855
import TenF3SWAR3857
import TenF3SWAR3887
import TenF3SWAR3888
import TenF3SWAR3890
import TenF3SWAR3953
import TenF3SWAR4509
import TenF3SWAR4825
import TenF3SWAR4895
import TenF3SWAR4899
import TenF3SWAR5125
import TenF3SWAR5185
import TenF3SWAR7645
import TenF3SWAR7656
import TenF3SWAR9113
import TenF3SWAR9171
import TenF3SWAR9176
import TenF3SWAR9463
import TenF3SWAR9471
import TenF3SWAR9472

/-! Complete elimination of all 5 remaining 3-forced-edge `K₅` forced-colour classes
(`DenseFive.tenTagsClosedF3 = [14, 31, 34, 39, 733]`), closing all 24 `f ≥ 3` `K₅` classes
(100% of `atlasB10.txt`, `9,723` distinct orbits total across `k5-forced4` and `k5-forced3`).
Combines:
- The 5-class combinatorial orbit-routing cover (`TenF3CourseAll.all_tenF3`), reducing all `16,225`
  local gate tables to `8,152` covered orbits plus the `49` explicit star tuples in `tenF3Extra`;
- The `21` combinatorial star refutations in `TenF3Comb` (`20` flexible-order `Can` proofs + `1`
  direct `bound ≤ 9` proof on `t3380`);
- The `28` pure-kernel 10D hybrid SWAR Bernstein + SOS + telescopic subset-`K₃+K₂` boundary-face
  refutations (`TenF3SWAR*`, `30,535` 10D leaves, `177` depth-2 `Ord9Step` proofs, `147` subset
  `K₃+K₂` boundary faces), leaving only the `6` low-forced (`f ≤ 2`) `K₅` classes
  `tenTagsF2 = [0, 1, 4, 5, 30, 33]`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.K5Forced3
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (ten tenF3Extra Can)
open Bundles.Profile (turn)
open DenseFive
noncomputable section

/-- The 6 remaining `K₅` forced-colour classes (`f ≤ 2` forced edges: `f = 2` on `4, 5, 30, 33`,
`f = 1` on `1`, `f = 0` on `0`) after eliminating all 24 `f ≥ 3` classes. -/
def tenTagsF2 : List ℕ := [0, 1, 4, 5, 30, 33]

private lemma tenTagsRem_partition :
    ∀ k ∈ K5Forced4.tenTagsRem, k ∈ tenTagsF2 ∨ k ∈ tenTagsClosedF3 := by decide

theorem ten_forced3_refine {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hcrit : Critical p t ten K5Forced4.tenTagsRem) :
    Critical p t ten tenTagsF2 := by
  obtain ⟨r, hr, D, c, k, hk_mem, hpaint, R, hR_cand, hSigned, hListed, hNotCan⟩ := hcrit
  rcases tenTagsRem_partition k hk_mem with hrem | hcl
  · exact ⟨r, hr, D, c, k, hrem, hpaint, R, hR_cand, hSigned, hListed, hNotCan⟩
  · exfalso
    obtain ⟨R', hStored, hCfg, hSigned'⟩ := fixed_data ht D c
    have hNotCan' : ¬Can ten R' := signed_cannot ht (decoded ht hr) hSigned'
    rw [hpaint] at hCfg
    obtain ⟨U, hU, σ, b, hb⟩ := (all_tenF3 k hcl R' hStored hCfg).resolve_left hNotCan'
    have hP : Pattern p t r ten U := by
      refine ⟨D, c, σ, b, ?_, ?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp (hb.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))).2
      · intro s x hx
        exact hb.2 _ _ (hSigned' (turn c s) (invert c x) (side_iff.mpr hx))
    have hNC : ¬Can ten U.rows := fun h => hNotCan' (Bundles.Masks.reuse hb h)
    simp only [tenF3Extra, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact TenF3SWAR0.t0_impossible ht hr hn h11 hP
    · exact TenF3SWAR55.t55_impossible ht hr hn h11 hP
    · exact TenF3SWAR57.t57_impossible ht hr hn h11 hP
    · exact TenF3SWAR64.t64_impossible ht hr hn h11 hP
    · exact TenF3SWAR250.t250_impossible ht hr hn h11 hP
    · exact TenF3SWAR515.t515_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t517_can
    · exact hNC TenF3Comb.t3355_can
    · exact TenF3Comb.t3380_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t3710_can
    · exact hNC TenF3Comb.t3735_can
    · exact TenF3SWAR3760.t3760_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t3815_can
    · exact TenF3SWAR3840.t3840_impossible ht hr hn h11 hP
    · exact TenF3SWAR3855.t3855_impossible ht hr hn h11 hP
    · exact TenF3SWAR3857.t3857_impossible ht hr hn h11 hP
    · exact TenF3SWAR3887.t3887_impossible ht hr hn h11 hP
    · exact TenF3SWAR3888.t3888_impossible ht hr hn h11 hP
    · exact TenF3SWAR3890.t3890_impossible ht hr hn h11 hP
    · exact TenF3SWAR3953.t3953_impossible ht hr hn h11 hP
    · exact TenF3SWAR4509.t4509_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t4607_can
    · exact hNC TenF3Comb.t4620_can
    · exact TenF3SWAR4825.t4825_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t4885_can
    · exact TenF3SWAR4895.t4895_impossible ht hr hn h11 hP
    · exact TenF3SWAR4899.t4899_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t4914_can
    · exact hNC TenF3Comb.t4915_can
    · exact hNC TenF3Comb.t4929_can
    · exact hNC TenF3Comb.t4944_can
    · exact TenF3SWAR5125.t5125_impossible ht hr hn h11 hP
    · exact TenF3SWAR5185.t5185_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t5525_can
    · exact hNC TenF3Comb.t5529_can
    · exact hNC TenF3Comb.t5544_can
    · exact TenF3SWAR7645.t7645_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t7647_can
    · exact TenF3SWAR7656.t7656_impossible ht hr hn h11 hP
    · exact TenF3SWAR9113.t9113_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t9114_can
    · exact hNC TenF3Comb.t9116_can
    · exact hNC TenF3Comb.t9119_can
    · exact TenF3SWAR9171.t9171_impossible ht hr hn h11 hP
    · exact TenF3SWAR9176.t9176_impossible ht hr hn h11 hP
    · exact hNC TenF3Comb.t9310_can
    · exact TenF3SWAR9463.t9463_impossible ht hr hn h11 hP
    · exact TenF3SWAR9471.t9471_impossible ht hr hn h11 hP
    · exact TenF3SWAR9472.t9472_impossible ht hr hn h11 hP

def K5Forced3Cases (p : Bias) (t : Tab) :=
  (12 ≤ (live p).card ∧ Wire.short p = ∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    ((live p).card = 11 ∧ Critical p t ten tenTagsF2)

theorem k5_forced3_cases {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : K5Forced3Cases p t := by
  rcases K5Forced4.k5_forced4_cases ht hn with h12 | ⟨h11, hcrit⟩
  · exact .inl h12
  · exact .inr ⟨h11, ten_forced3_refine ht hn h11 hcrit⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.K5Forced3

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

def K5Forced3Counter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 11 ≤ (live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧ DenseFive.Filtered p (table g) ∧
    DenseFive.FinalCases p (table g) ∧ Eleven.ElevenCases p (table g) ∧
    Twelve.TwelveCases p (table g) ∧ K5Forced4.K5Forced4Cases p (table g) ∧
    K5Forced3.K5Forced3Cases p (table g) ∧
    32768 * (headPoly p (table g)) ^ 4 ≤ 1 ∧ headScore 2 j (pairBias j) < headPoly p (table g)

theorem k5_forced3_iff {j : ℝ} (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j) :
    K5Forced3Counter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j) < min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p, g, w, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩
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
    Twelve.twelve_cases H hn, K5Forced4.k5_forced4_cases H hn, K5Forced3.k5_forced3_cases H hn,
    value_half, hv⟩

theorem seven_k5_forced3_iff :
    IsGreatest (groupPairsValues ((7 - 3) / 2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0 : ℝ) 1, rootEq j ∧ K5Forced3Counter j := by
  rw [seven_k5_forced4_iff]
  apply not_congr
  constructor
  · rintro ⟨j, hj, he, hc⟩
    exact ⟨j, hj, he, (k5_forced3_iff hj he).mpr ((k5_forced4_iff hj he).mp hc)⟩
  rintro ⟨j, hj, he, hc⟩
  exact ⟨j, hj, he, (k5_forced4_iff hj he).mpr ((k5_forced3_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
