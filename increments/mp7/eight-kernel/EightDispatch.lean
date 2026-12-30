import EightEdgeWitData
import EightEdgeCerts
import EightBits
import EightDecode
import EightFreeze

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- Soundness of `checkOne8` for ANY 7-vertex 8-edge graph (`G1..G5`), for ALL odd `n = 7 + 2k ≥ 7`! -/
lemma checkOne8_dispatch {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (H T : ℕ)
    (hH_bits : ∀ u : Fin 8 → Bool, H.testBit (bits8 u) = (g 0 u && g 1 u && g 2 u && g 3 u && g 4 u && g 5 u && g 6 u))
    (hT_bits : ∀ u : Fin 8 → Bool, T.testBit (bits8 u) = ((!g 0 u) && (!g 1 u) && (!g 2 u) && (!g 3 u) && (!g 4 u) && (!g 5 u) && (!g 6 u)))
    (pbTree : PairTree8) (wit : ℕ)
    (hchk : checkOne8 pbTree H T wit = true)
    (hpb_dom : 25 ≤ wit →
      (H &&& (pbTree.get (wit - 25)).1) = H →
      (T &&& (pbTree.get (wit - 25)).2) = T →
      ∀ (a : I) {w : ℝ}, IsGreatest (groupPairsValues ((n - 3) / 2)) w →
        min ((a : ℝ) ^ k * evalMask8 H p) ((1 - (a : ℝ)) ^ k * evalMask8 T p) ≤ w)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  have hH_ev : eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) = evalMask8 H p := by
    unfold eval8 evalMask8 mu8; apply Finset.sum_congr rfl; intro u _; rw [hH_bits u]
  have hT_ev : eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) = evalMask8 T p := by
    unfold eval8 evalMask8 mu8; apply Finset.sum_congr rfl; intro u _; rw [hT_bits u]
  have hw0 : 0 ≤ w := by
    have hmem : min ((1 - (0 : ℝ)) ^ 3 * (0 : ℝ) ^ ((n - 3) / 2))
        ((3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3) * (1 - (0 : ℝ)) ^ ((n - 3) / 2)) ∈
        groupPairsValues ((n - 3) / 2) := ⟨0, by simp, 0, by simp, rfl⟩
    have := hw.2 hmem; simp at this; exact this
  unfold checkOne8 at hchk
  split_ifs at hchk with hw0_eq hw9 hw17 hw25
  · -- Case 0: `H = 0 ∨ T = 0`!
    simp only [Bool.or_eq_true, beq_iff_eq] at hchk
    rw [hH_ev, hT_ev]
    rcases hchk with rfl | rfl
    · have h0 : evalMask8 0 p = 0 := by unfold evalMask8; simp
      rw [h0, mul_zero]; exact (min_le_left _ _).trans hw0
    · have h0 : evalMask8 0 p = 0 := by unfold evalMask8; simp
      rw [h0, mul_zero]; exact (min_le_right _ _).trans hw0
  · -- Case 1..8: Decoding edge `j0 = wit - 1`!
    let j0 : Fin 8 := ⟨wit - 1, by omega⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    refine decoding8_edge_le ho hn h7k p hp e he_inj g hseen j0 ?_ ?_ a hw
    · intro u hu
      have hb := congrArg (fun x => x.testBit (bits8 u)) hchk.1
      rw [Nat.testBit_and, Nat.zero_testBit, hH_bits u, hu, Bool.true_and, mask0_8_testBit j0 u] at hb
      cases h : u j0 <;> simp [h] at hb ⊢
    · intro u hu
      have hb := congrArg (fun x => x.testBit (bits8 u)) hchk.2
      rw [Nat.testBit_and, Nat.zero_testBit, hT_bits u, hu, Bool.true_and, mask1_8_testBit j0 u] at hb
      exact hb
  · -- Case 9..16: `H`-independent edge `j0 = wit - 9`!
    let j0 : Fin 8 := ⟨wit - 9, by omega⟩
    simp only [beq_iff_eq] at hchk
    refine indepH8_edge_le ho hn h7k p hp e he_inj g hg_mono hseen j0 ?_ a hw
    intro z
    let uF := Function.update z j0 false
    let uT := Function.update z j0 true
    have huF_j : uF j0 = false := Function.update_self j0 false z
    have huT_eq : uT = Function.update uF j0 true := funext fun j => by by_cases h : j = j0 <;> simp [uT, uF, h]
    have hb := congrArg (fun x => x.testBit (bits8 uF)) hchk
    rw [Nat.testBit_and, Nat.testBit_and, pow2pow_eq j0, Nat.testBit_div_two_pow,
        mask0_8_testBit j0 uF, huF_j] at hb
    simp only [Bool.not_false, Bool.and_true] at hb
    rw [← bits8_update_add uF j0 huF_j, ← huT_eq, hH_bits uF, hH_bits uT] at hb
    exact hb
  · -- Case 17..24: `T`-independent edge `j0 = wit - 17`!
    let j0 : Fin 8 := ⟨wit - 17, by omega⟩
    simp only [beq_iff_eq] at hchk
    refine indepT8_edge_le ho hn h7k p hp e he_inj g hg_mono hseen j0 ?_ a hw
    intro z
    let uF := Function.update z j0 false
    let uT := Function.update z j0 true
    have huF_j : uF j0 = false := Function.update_self j0 false z
    have huT_eq : uT = Function.update uF j0 true := funext fun j => by by_cases h : j = j0 <;> simp [uT, uF, h]
    have hb := congrArg (fun x => x.testBit (bits8 uF)) hchk
    rw [Nat.testBit_and, Nat.testBit_and, pow2pow_eq j0, Nat.testBit_div_two_pow,
        mask0_8_testBit j0 uF, huF_j] at hb
    simp only [Bool.not_false, Bool.and_true] at hb
    rw [← bits8_update_add uF j0 huF_j, ← huT_eq, hT_bits uF, hT_bits uT] at hb
    exact hb
  · -- Case ≥ 25: Pullback domination!
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [hH_ev, hT_ev]
    exact hpb_dom (by omega) hchk.1 hchk.2 a hw

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
