import EightEdgeWitData
import EightEdgeCerts
import EightClass
import EightDispatch
import EightEssential
import EightSlice

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

lemma graph7_to_eval8 {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (target : Fin 7 → Fin 7 → Prop) (hG : IsGraph7 p S target)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (hcovE : BinaryReduction.Sparse.Covers (Finset.univ.image e))
    (hedge : ∀ i j : Fin 7, target i j → ∃ r : Fin 8, (e r).val = {i, j} ∨ (e r).val = {j, i})
    (a : I) :
    ∃ (p8 : Fin 8 → ℝ) (_hp8 : ∀ j, p8 j ∈ Set.Icc (0 : ℝ) 1) (g : Fin 7 → (Fin 8 → Bool) → Bool),
      (∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true) ∧
      (∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z') ∧
      floorPay p t S k a ≤
        min ((a : ℝ) ^ k * eval8 p8 (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
            ((1 - (a : ℝ)) ^ k * eval8 p8 (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) := by
  classical
  obtain ⟨v, hv_inj, hSeq, hadj⟩ := hG
  let E : Finset (Die 7) := Finset.univ.image e
  have hcov_in : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1; have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxS : x ∈ S := hds (by rw [hdeq]; simp); have hyS : y ∈ S := hds (by rw [hdeq]; simp)
    rw [hSeq] at hxS hyS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    have htar := (hadj i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    obtain ⟨r, hr | hr⟩ := hedge i j htar
    · exact ⟨e r, Finset.mem_image_of_mem e (Finset.mem_univ r), by rw [hr, hdeq, Finset.image_insert, Finset.image_singleton]⟩
    · exact ⟨e r, Finset.mem_image_of_mem e (Finset.mem_univ r), by rw [hr, hdeq, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]⟩
  obtain ⟨q7, t7, ht7, hlive7, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  obtain ⟨g, hg_mono, hg_seen, hH_eq, hT_eq⟩ := bin7_to_eval8 q7 t7 ht7 e he_inj hlive7
  refine ⟨fun j => (q7 (e j) : ℝ), fun j => (q7 (e j)).property, g, hg_mono, hg_seen, ?_⟩
  have h1 : floorPay p t S k a ≤ min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) :=
    min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  rwa [hH_eq, hT_eq] at h1

def mkPair7 (x y : Fin 7) (h : x ≠ y) : Die 7 := ⟨{x, y}, Finset.card_pair h⟩

/-- Helper: given all 7 vertex bitmasks `v0..v6` (with `fixV` equal to the fixed `AND` mask)
and a witness from `checkSlice5_extract`, dispatch `checkOne8_dispatch` + `pb_dom_of_valid`! -/
lemma finish_eval8_slice {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p' : Fin 8 → ℝ) (hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g' : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg'_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g' i z = true → g' i z' = true)
    (hseen' : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g' i z = g' i z')
    (orbsRaw : List (ℕ × ℕ)) (pbTree : PairTree8) (nOrbs nAuts : ℕ) (hnO : 0 < nOrbs) (hnA : 0 < nAuts)
    (autPerm : ℕ → Fin 8 → Fin 8) (autEquiv : ℕ → Equiv.Perm (Fin 8))
    (haut : ∀ s (j : Fin 8), (autEquiv s) j = autPerm (s % nAuts) j)
    (horbs_sound : ∀ (oi : Fin nOrbs) (q : Fin 8 → ℝ), (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {m k' : ℕ}, m = k' + 2 → 0 < m → ∀ {w : ℝ} {b : I}, IsGreatest (groupPairsValues m) w →
        min ((b : ℝ) ^ k' * evalMask8 (orbsRaw.getD oi.val (0, 0)).1 q)
            ((1 - (b : ℝ)) ^ k' * evalMask8 (orbsRaw.getD oi.val (0, 0)).2 q) ≤ w)
    (hvalid : (List.range 103).all (fun idx =>
      let N := 2 * nAuts * nOrbs
      let k' := if idx < N then idx else N - 1
      let sym := k' / nOrbs
      let oi := k' % nOrbs
      let ep := autPerm (sym % nAuts)
      let fl := (sym / nAuts) == 1
      let o := orbsRaw.getD oi (0, 0)
      let pH := pullbackMask8 ep fl (if fl then o.2 else o.1)
      let pT := pullbackMask8 ep fl (if fl then o.1 else o.2)
      pbTree.get idx == (pH, pT)) = true)
    (H T wit : ℕ) (hwit_lt : wit < 128) (hchk : checkOne8 pbTree H T wit = true)
    (hH_bits : ∀ u : Fin 8 → Bool, H.testBit (bits8 u) = (g' 0 u && g' 1 u && g' 2 u && g' 3 u && g' 4 u && g' 5 u && g' 6 u))
    (hT_bits : ∀ u : Fin 8 → Bool, T.testBit (bits8 u) = ((!g' 0 u) && (!g' 1 u) && (!g' 2 u) && (!g' 3 u) && (!g' 4 u) && (!g' 5 u) && (!g' 6 u)))
    (a' : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a' : ℝ) ^ k * eval8 p' (fun z => g' 0 z && g' 1 z && g' 2 z && g' 3 z && g' 4 z && g' 5 z && g' 6 z))
        ((1 - (a' : ℝ)) ^ k * eval8 p' (fun z => (!g' 0 z) && (!g' 1 z) && (!g' 2 z) && (!g' 3 z) && (!g' 4 z) && (!g' 5 z) && (!g' 6 z))) ≤ w := by
  have hmk : (n - 3) / 2 = k + 2 := by omega
  have hm_pos : 0 < (n - 3) / 2 := by omega
  refine checkOne8_dispatch ho hn h7k p' hp' e he_inj g' hg'_mono hseen' H T hH_bits hT_bits pbTree wit hchk ?_ a' hw
  intro hw25 hHsub hTsub b0 w0 hw0
  exact pb_dom_of_valid hmk hm_pos orbsRaw pbTree nOrbs nAuts hnO hnA autPerm autEquiv haut
    horbs_sound hvalid p' hp' hwit_lt hw25 hHsub hTsub b0 hw0

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
