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

def autG2Perm : ℕ → Fin 8 → Fin 8
  | 0 => id
  | 1 => fun e => match e with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | 6 => 7 | 7 => 6
  | 2 => fun e => match e with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 6
  | _ => fun e => match e with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2 | 6 => 6 | 7 => 7

def autG2Equiv (s : ℕ) : Equiv.Perm (Fin 8) :=
  { toFun := autG2Perm (s % 4), invFun := autG2Perm (s % 4),
    left_inv := fun e => by have h : s % 4 < 4 := Nat.mod_lt _ (by decide); interval_cases (s % 4) <;> fin_cases e <;> rfl,
    right_inv := fun e => by have h : s % 4 < 4 := Nat.mod_lt _ (by decide); interval_cases (s % 4) <;> fin_cases e <;> rfl }

lemma g2OrbsRaw_sound (oi : Fin 3) (q : Fin 8 → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {b : I} (hw : IsGreatest (groupPairsValues m) w) :
    min ((b : ℝ) ^ k * evalMask8 (g2OrbsRaw.getD oi.val (0, 0)).1 q)
        ((1 - (b : ℝ)) ^ k * evalMask8 (g2OrbsRaw.getD oi.val (0, 0)).2 q) ≤ w := by
  fin_cases oi
  · exact checkTree8_sound tree_g2_0 orb_g2_0_H orb_g2_0_T cert_g2_0_ok q hq hmk hm hw
  · exact checkTree8_sound tree_g2_1 orb_g2_1_H orb_g2_1_T cert_g2_1_ok q hq hmk hm hw
  · exact checkTree8_sound tree_g2_2 orb_g2_2_H orb_g2_2_T cert_g2_2_ok q hq hmk hm hw

set_option maxRecDepth 4000 in
lemma g2PbTree_valid :
    (List.range 103).all (fun idx =>
      let N := 2 * 4 * 3
      let k' := if idx < N then idx else N - 1
      let sym := k' / 3
      let oi := k' % 3
      let ep := autG2Perm (sym % 4)
      let fl := (sym / 4) == 1
      let o := g2OrbsRaw.getD oi (0, 0)
      let pH := pullbackMask8 ep fl (if fl then o.2 else o.1)
      let pT := pullbackMask8 ep fl (if fl then o.1 else o.2)
      g2PbTree.get idx == (pH, pT)) = true := by decide

lemma g2V0_eq : g2V0 = sorted3.map (lift3_8 0 1 2) := by decide
lemma g2V1_eq : g2V1 = sorted3.map (lift3_8 3 4 5) := by decide
lemma g2V2_eq : g2V2 = lift2_8 3 6 8 := by decide
lemma g2V3_eq : g2V3 = SevenEdgeWitData.f2List.map (lift2_8 4 7) := by decide
lemma g2V4_eq : g2V4 = SevenEdgeWitData.f2List.map (lift2_8 0 7) := by decide
lemma g2V5_eq : g2V5 = SevenEdgeWitData.f2List.map (lift2_8 1 6) := by decide
lemma g2V6_eq : g2V6 = SevenEdgeWitData.f2List.map (lift2_8 2 5) := by decide

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
