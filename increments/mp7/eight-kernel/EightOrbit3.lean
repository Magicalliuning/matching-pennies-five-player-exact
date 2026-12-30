import EightEdgeWitData
import EightEdgeCerts
import EightInclusion
import EightAction

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

def autG3Perm : ℕ → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun e => match e with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7
  | 2 => fun e => match e with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 3 => fun e => match e with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 7
  | 4 => fun e => match e with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 6
  | 5 => fun e => match e with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 7 | 7 => 6
  | 6 => fun e => match e with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 6
  | _ => fun e => match e with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 7 | 7 => 6

def autG3InvIdx : ℕ → ℕ
  | 5 => 6 | 6 => 5 | k => k

def autG3Equiv (s : ℕ) : Equiv.Perm (Fin 8) :=
  { toFun := autG3Perm (s % 8), invFun := autG3Perm (autG3InvIdx (s % 8)),
    left_inv := fun e => by have h : s % 8 < 8 := Nat.mod_lt _ (by decide); interval_cases (s % 8) <;> fin_cases e <;> rfl,
    right_inv := fun e => by have h : s % 8 < 8 := Nat.mod_lt _ (by decide); interval_cases (s % 8) <;> fin_cases e <;> rfl }

lemma g3OrbsRaw_sound (oi : Fin 3) (q : Fin 8 → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {b : I} (hw : IsGreatest (groupPairsValues m) w) :
    min ((b : ℝ) ^ k * evalMask8 (g3OrbsRaw.getD oi.val (0, 0)).1 q)
        ((1 - (b : ℝ)) ^ k * evalMask8 (g3OrbsRaw.getD oi.val (0, 0)).2 q) ≤ w := by
  fin_cases oi
  · exact checkTree8_sound tree_g3_0 orb_g3_0_H orb_g3_0_T cert_g3_0_ok q hq hmk hm hw
  · exact checkTree8_sound tree_g3_1 orb_g3_1_H orb_g3_1_T cert_g3_1_ok q hq hmk hm hw
  · exact checkTree8_sound tree_g3_2 orb_g3_2_H orb_g3_2_T cert_g3_2_ok q hq hmk hm hw

def g3PbCheck (idx : ℕ) : Bool :=
  let N := 2 * 8 * 3
  let k' := if idx < N then idx else N - 1
  let sym := k' / 3
  let oi := k' % 3
  let ep := autG3Perm (sym % 8)
  let fl := (sym / 8) == 1
  let o := g3OrbsRaw.getD oi (0, 0)
  let pH := pullbackMask8 ep fl (if fl then o.2 else o.1)
  let pT := pullbackMask8 ep fl (if fl then o.1 else o.2)
  g3PbTree.get idx == (pH, pT)

set_option maxRecDepth 4000 in
lemma g3PbTree_valid_0 : (List.range 35).all (fun i => g3PbCheck i) = true := by decide
set_option maxRecDepth 4000 in
lemma g3PbTree_valid_1 : (List.range 35).all (fun i => g3PbCheck (35 + i)) = true := by decide
set_option maxRecDepth 4000 in
lemma g3PbTree_valid_2 : (List.range 33).all (fun i => g3PbCheck (70 + i)) = true := by decide

lemma g3PbTree_valid : (List.range 103).all g3PbCheck = true := by
  rw [List.all_eq_true]; intro idx hidx; rw [List.mem_range] at hidx
  by_cases h1 : idx < 35
  · exact List.all_eq_true.mp g3PbTree_valid_0 idx (List.mem_range.mpr h1)
  · by_cases h2 : idx < 70
    · simpa [show 35 + (idx - 35) = idx by omega] using List.all_eq_true.mp g3PbTree_valid_1 (idx - 35) (List.mem_range.mpr (by omega))
    · simpa [show 70 + (idx - 70) = idx by omega] using List.all_eq_true.mp g3PbTree_valid_2 (idx - 70) (List.mem_range.mpr (by omega))

lemma g3V0_eq : g3V0 = sorted3.map (lift3_8 0 1 2) := by decide
lemma g3V1_eq : g3V1 = sorted3.map (lift3_8 3 4 5) := by decide
lemma g3V2_eq : g3V2 = lift2_8 0 6 8 := by decide
lemma g3V3_eq : g3V3 = SevenEdgeWitData.f2List.map (lift2_8 3 7) := by decide
lemma g3V4_eq : g3V4 = SevenEdgeWitData.f2List.map (lift2_8 4 7) := by decide
lemma g3V5_eq : g3V5 = SevenEdgeWitData.f2List.map (lift2_8 1 6) := by decide
lemma g3V6_eq : g3V6 = SevenEdgeWitData.f2List.map (lift2_8 2 5) := by decide

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
