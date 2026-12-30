import EightEdgeWitData
import EightEdgeCerts
import EightBits

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- Generic pullback-domination soundness for any of `G1..G5` (`nOrbs`, `nAuts`, `pbTree`). -/
lemma pb_dom_of_valid {n k : ℕ} (hmk : (n - 3) / 2 = k + 2) (hm_pos : 0 < (n - 3) / 2)
    (orbsRaw : List (ℕ × ℕ)) (pbTree : PairTree8) (nOrbs nAuts : ℕ) (hnO : 0 < nOrbs) (_hnA : 0 < nAuts)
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
    (p' : Fin 8 → ℝ) (hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1)
    {H T wit : ℕ} (hwit_lt : wit < 128) (hw25 : 25 ≤ wit)
    (hHsub : (H &&& (pbTree.get (wit - 25)).1) = H)
    (hTsub : (T &&& (pbTree.get (wit - 25)).2) = T)
    (b0 : I) {w0 : ℝ} (hw0 : IsGreatest (groupPairsValues ((n - 3) / 2)) w0) :
    min ((b0 : ℝ) ^ k * evalMask8 H p') ((1 - (b0 : ℝ)) ^ k * evalMask8 T p') ≤ w0 := by
  have hval := List.all_eq_true.mp hvalid (wit - 25) (List.mem_range.mpr (by omega))
  dsimp only at hval
  simp only [beq_iff_eq] at hval
  let N := 2 * nAuts * nOrbs
  set k' := if wit - 25 < N then wit - 25 else N - 1
  set sym := k' / nOrbs
  let oi : Fin nOrbs := ⟨k' % nOrbs, Nat.mod_lt _ hnO⟩
  let σ := autEquiv sym
  set fl := (sym / nAuts == 1)
  have hep : autPerm (sym % nAuts) = σ := funext fun j => (haut sym j).symm
  rw [hval, hep] at hHsub hTsub
  have hmH := evalMask8_mono hHsub p' hp'
  have hmT := evalMask8_mono hTsub p' hp'
  rw [evalMask8_pullback] at hmH hmT
  let q8 : Fin 8 → ℝ := fun j => if fl then 1 - p' (σ.symm j) else p' (σ.symm j)
  have hq8 : ∀ j, q8 j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    dsimp only [q8]; cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hp' _
    · exact ⟨sub_nonneg.mpr (hp' _).2, sub_le_self _ (hp' _).1⟩
  have hq8_def : (fun j => if fl = true then 1 - p' (σ.symm j) else p' (σ.symm j)) = q8 := rfl
  rw [hq8_def] at hmH hmT
  by_cases hfl : sym / nAuts = 1
  · rw [if_pos hfl] at hmH hmT
    let b1 : I := ⟨1 - (b0 : ℝ), sub_nonneg.mpr b0.property.2, sub_le_self _ b0.property.1⟩
    have hcert := horbs_sound oi q8 hq8 hmk hm_pos (b := b1) hw0
    have hsw : min ((b1 : ℝ) ^ k * evalMask8 (orbsRaw.getD oi.val (0, 0)).1 q8)
        ((1 - (b1 : ℝ)) ^ k * evalMask8 (orbsRaw.getD oi.val (0, 0)).2 q8) =
        min ((b0 : ℝ) ^ k * evalMask8 (orbsRaw.getD oi.val (0, 0)).2 q8)
        ((1 - (b0 : ℝ)) ^ k * evalMask8 (orbsRaw.getD oi.val (0, 0)).1 q8) := by
      dsimp only [b1]; rw [show (1 : ℝ) - (1 - (b0 : ℝ)) = (b0 : ℝ) by ring, min_comm]
    rw [hsw] at hcert
    exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
      (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert
  · rw [if_neg hfl] at hmH hmT
    have hcert := horbs_sound oi q8 hq8 hmk hm_pos (b := b0) hw0
    exact (min_le_min (mul_le_mul_of_nonneg_left hmH (pow_nonneg b0.property.1 k))
      (mul_le_mul_of_nonneg_left hmT (pow_nonneg (sub_nonneg.mpr b0.property.2) k))).trans hcert

-- Coordinate extraction helpers for `lift2_8 / lift3_8 / lift4_8`
lemma coord8 (u : Fin 8 → Bool) (e : Fin 8) :
    ((bits8 u / 2 ^ e.val) &&& 1) = if u e then 1 else 0 := testBit_bits8_coord u e

def z8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
