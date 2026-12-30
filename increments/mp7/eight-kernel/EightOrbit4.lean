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

def autG4Perm : ℕ → Fin 8 → Fin 8
  | 0 => id
  | _ => fun e => match e with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | 6 => 7 | 7 => 6

def autG4Equiv (s : ℕ) : Equiv.Perm (Fin 8) :=
  { toFun := autG4Perm (s % 2), invFun := autG4Perm (s % 2),
    left_inv := fun e => by have h : s % 2 < 2 := Nat.mod_lt _ (by decide); interval_cases (s % 2) <;> fin_cases e <;> rfl,
    right_inv := fun e => by have h : s % 2 < 2 := Nat.mod_lt _ (by decide); interval_cases (s % 2) <;> fin_cases e <;> rfl }

lemma g4OrbsRaw_sound (oi : Fin 2) (q : Fin 8 → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 2) (hm : 0 < m) {w : ℝ} {b : I} (hw : IsGreatest (groupPairsValues m) w) :
    min ((b : ℝ) ^ k * evalMask8 (g4OrbsRaw.getD oi.val (0, 0)).1 q)
        ((1 - (b : ℝ)) ^ k * evalMask8 (g4OrbsRaw.getD oi.val (0, 0)).2 q) ≤ w := by
  fin_cases oi
  · exact checkTree8_sound tree_g4_0 orb_g4_0_H orb_g4_0_T cert_g4_0_ok q hq hmk hm hw
  · exact checkTree8_sound tree_g4_1 orb_g4_1_H orb_g4_1_T cert_g4_1_ok q hq hmk hm hw

set_option maxRecDepth 4000 in
lemma g4PbTree_valid :
    (List.range 103).all (fun idx =>
      let N := 2 * 2 * 2
      let k' := if idx < N then idx else N - 1
      let sym := k' / 2
      let oi := k' % 2
      let ep := autG4Perm (sym % 2)
      let fl := (sym / 2) == 1
      let o := g4OrbsRaw.getD oi (0, 0)
      let pH := pullbackMask8 ep fl (if fl then o.2 else o.1)
      let pT := pullbackMask8 ep fl (if fl then o.1 else o.2)
      g4PbTree.get idx == (pH, pT)) = true := by decide

lemma g4V0_eq : g4V0 = sorted3.map (lift3_8 0 1 2) := by decide
lemma g4V1_eq : g4V1 = sorted3.map (lift3_8 0 3 4) := by decide
lemma g4V2_eq : g4V2 = lift2_8 5 6 8 := by decide
lemma g4V3_eq : g4V3 = SevenEdgeWitData.f2List.map (lift2_8 5 7) := by decide
lemma g4V4_eq : g4V4 = SevenEdgeWitData.f2List.map (lift2_8 3 7) := by decide
lemma g4V5_eq : g4V5 = SevenEdgeWitData.f2List.map (lift2_8 1 6) := by decide
lemma g4V6_eq : g4V6 = SevenEdgeWitData.f2List.map (lift2_8 2 4) := by decide

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
