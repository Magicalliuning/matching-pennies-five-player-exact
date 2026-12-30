import ElevenMask

/-! # Precomputed `freeBook` Tables, Graph Invariant Checkers, and Compact Stream Cert Verifier

Provides:
1. Precomputed literal `FB2_FF .. FB4_TT` (`fastBook`), proved equal to `Wire.freeBook`,
   with `rising_of_fastBook` and color-flip `revGate_mem_fastBook`.
2. Pure-Nat graph invariant checkers (`tipInfo`, `squareInfo`, `validCode`, `isAut`,
   `autEdge`, `applyAutCode`, `checkPow3`, `codeBitset`) for all 22 graphs `G0..G21`.
3. Zero-allocation 7-level `stepList` stream verifier (`checkEntry`) handling packed 78-bit
   `d0` wire certificates (`65,675` tables), `TableCert` (`1,806` `d1`/`mord`/`cyc` tables),
   and exact matching of the `12` analytic exceptions (`ElevenSWAR00..11`). -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenFreeBook
open BinaryReduction BinaryReduction.Rigidity Wire
open ElevenGraph (canonMask pairIdx)
open ElevenSWAR (pow3)
open Bundles.Masks (Idx neg topBits)
open ElevenMask

set_option exponentiation.threshold 1100

/-! ## 1. Precomputed `fastBook`, Monotonicity, and `Z₂` Gate Reversal -/

def FB2_FF : List ℕ := []
def FB2_FT : List ℕ := [8]
def FB2_TF : List ℕ := [14]
def FB2_TT : List ℕ := [8, 14]
def FB3_FF : List ℕ := [232]
def FB3_FT : List ℕ := [128, 168, 200, 224, 232]
def FB3_TF : List ℕ := [232, 234, 236, 248, 254]
def FB3_TT : List ℕ := [128, 168, 200, 224, 232, 234, 236, 248, 254]
def FB4_FF : List ℕ := [59520, 59528, 59552, 59560, 59584, 59592, 59616, 60032, 60040, 60064, 60072, 60096, 60104, 60128, 60136, 60544, 60552, 60576, 60584, 60608, 60616, 60640, 60648, 61056, 61088, 61096, 61120, 61128, 61152, 61160, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 64128, 64136, 64168, 64192, 64200, 64224, 64232, 64640, 64648, 64672, 64680, 64712, 64736, 64744, 65152, 65160, 65184, 65192, 65216, 65224, 65248, 65256]
def FB4_FT : List ℕ := [32768, 34944, 41088, 43008, 43136, 43144, 43168, 43648, 43688, 49280, 51200, 51328, 51336, 51392, 52352, 52424, 57344, 57472, 57504, 57536, 59392, 59520, 59528, 59552, 59560, 59584, 59592, 59616, 59904, 60032, 60040, 60064, 60072, 60096, 60104, 60128, 60136, 60416, 60544, 60552, 60576, 60584, 60608, 60616, 60640, 60648, 61056, 61088, 61096, 61120, 61128, 61152, 61160, 61568, 61664, 63488, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 64128, 64136, 64168, 64192, 64200, 64224, 64232, 64640, 64648, 64672, 64680, 64712, 64736, 64744, 65024, 65152, 65160, 65184, 65192, 65216, 65224, 65248, 65256]
def FB4_TF : List ℕ := [59520, 59528, 59552, 59560, 59584, 59592, 59616, 60032, 60040, 60064, 60072, 60074, 60096, 60104, 60128, 60136, 60544, 60552, 60576, 60584, 60608, 60616, 60620, 60640, 60648, 61056, 61088, 61096, 61120, 61128, 61152, 61160, 61162, 61164, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 63728, 64128, 64136, 64168, 64192, 64200, 64224, 64232, 64234, 64248, 64640, 64648, 64672, 64680, 64712, 64736, 64744, 64748, 64760, 65152, 65160, 65184, 65192, 65194, 65216, 65224, 65228, 65248, 65256, 65258, 65260, 65262, 65264, 65272, 65274, 65276, 65408, 65448, 65480, 65504, 65512, 65514, 65516, 65528, 65534]
def FB4_TT : List ℕ := [32768, 34944, 41088, 43008, 43136, 43144, 43168, 43648, 43688, 49280, 51200, 51328, 51336, 51392, 52352, 52424, 57344, 57472, 57504, 57536, 59392, 59520, 59528, 59552, 59560, 59584, 59592, 59616, 59904, 60032, 60040, 60064, 60072, 60074, 60096, 60104, 60128, 60136, 60416, 60544, 60552, 60576, 60584, 60608, 60616, 60620, 60640, 60648, 61056, 61088, 61096, 61120, 61128, 61152, 61160, 61162, 61164, 61568, 61664, 63488, 63616, 63624, 63648, 63656, 63680, 63688, 63712, 63720, 63728, 64128, 64136, 64168, 64192, 64200, 64224, 64232, 64234, 64248, 64640, 64648, 64672, 64680, 64712, 64736, 64744, 64748, 64760, 65024, 65152, 65160, 65184, 65192, 65194, 65216, 65224, 65228, 65248, 65256, 65258, 65260, 65262, 65264, 65272, 65274, 65276, 65408, 65448, 65480, 65504, 65512, 65514, 65516, 65528, 65534]

def fastBook (nf : ℕ) (a b : Bool) : List ℕ :=
  match nf, a, b with
  | 0, true, false  => [1]
  | 0, false, true  => [0]
  | 1, true, true   => [2]
  | 2, false, false => FB2_FF
  | 2, false, true  => FB2_FT
  | 2, true, false  => FB2_TF
  | 2, true, true   => FB2_TT
  | 3, false, false => FB3_FF
  | 3, false, true  => FB3_FT
  | 3, true, false  => FB3_TF
  | 3, true, true   => FB3_TT
  | 4, false, false => FB4_FF
  | 4, false, true  => FB4_FT
  | 4, true, false  => FB4_TF
  | 4, true, true   => FB4_TT
  | _, _, _         => []

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma mem_fastBook_of_freeBook (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4) (a b : Bool)
    {m : ℕ} (hm : m ∈ Wire.freeBook n a b) : m ∈ fastBook n a b := by
  have hall : ∀ a b : Bool,
      (Wire.freeBook 2 a b).all (fun x => (fastBook 2 a b).contains x) = true ∧
      (Wire.freeBook 3 a b).all (fun x => (fastBook 3 a b).contains x) = true ∧
      (Wire.freeBook 4 a b).all (fun x => (fastBook 4 a b).contains x) = true := by decide
  rcases hn with rfl | rfl | rfl
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (hall a b).1 m hm)
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (hall a b).2.1 m hm)
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (hall a b).2.2 m hm)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma rising_of_fastBook :
    ∀ (nf : ℕ), nf ≤ 4 → ∀ (a b : Bool), ∀ m ∈ fastBook nf a b, risingMask nf m = true := by
  have h0 : ∀ a b : Bool, (fastBook 0 a b).all (risingMask 0) = true := by decide
  have h1 : ∀ a b : Bool, (fastBook 1 a b).all (risingMask 1) = true := by decide
  have h2 : ∀ a b : Bool, (fastBook 2 a b).all (risingMask 2) = true := by decide
  have h3 : ∀ a b : Bool, (fastBook 3 a b).all (risingMask 3) = true := by decide
  have h4 : ∀ a b : Bool, (fastBook 4 a b).all (risingMask 4) = true := by decide
  intro nf hnf a b m hm
  interval_cases nf
  · exact List.all_eq_true.mp (h0 a b) m hm
  · exact List.all_eq_true.mp (h1 a b) m hm
  · exact List.all_eq_true.mp (h2 a b) m hm
  · exact List.all_eq_true.mp (h3 a b) m hm
  · exact List.all_eq_true.mp (h4 a b) m hm

/-- Color-flip dual of an `nf`-input Boolean gate bitmask: `z ↦ !m[(2^nf - 1) - z]`. -/
def revGate (nf m : ℕ) : ℕ :=
  let N := 1 <<< nf
  (List.range N).foldl (fun acc z => if !m.testBit (N - 1 - z) then acc ||| (1 <<< z) else acc) 0

private lemma testBit_foldl_or (p : ℕ → Bool) (l : List ℕ) (acc k : ℕ) :
    (l.foldl (fun a z => if p z then a ||| (1 <<< z) else a) acc).testBit k =
      (acc.testBit k || l.any (fun z => p z && (z == k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    cases hp : p a
    · simp
    · simp only [↓reduceIte, Bool.true_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow]
      by_cases h : a = k
      · subst h; simp
      · have hbeq : (a == k) = false := beq_false_of_ne h
        simp [h, hbeq]

lemma revGate_testBit {nf m z : ℕ} (hz : z < 1 <<< nf) :
    (revGate nf m).testBit z = !(m.testBit ((1 <<< nf) - 1 - z)) := by
  unfold revGate
  rw [testBit_foldl_or (fun u => !m.testBit ((1 <<< nf) - 1 - u)) (List.range (1 <<< nf)) 0 z]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases hb : !m.testBit ((1 <<< nf) - 1 - z)
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨u, _, hpu⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpu
    obtain ⟨hp, rfl⟩ := hpu
    rw [hb] at hp; exact Bool.false_ne_true hp
  · apply List.any_eq_true.mpr
    exact ⟨z, List.mem_range.mpr hz, by simp [hb]⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma revGate_mem_fastBook (n : ℕ) (hn : n = 2 ∨ n = 3 ∨ n = 4) (a b : Bool)
    {m : ℕ} (hm : m ∈ fastBook n b a) : revGate n m ∈ fastBook n a b := by
  have h2 : ∀ a b : Bool, (fastBook 2 b a).all (fun m => (fastBook 2 a b).contains (revGate 2 m)) = true := by decide
  have h3 : ∀ a b : Bool, (fastBook 3 b a).all (fun m => (fastBook 3 a b).contains (revGate 3 m)) = true := by decide
  have h4 : ∀ a b : Bool, (fastBook 4 b a).all (fun m => (fastBook 4 a b).contains (revGate 4 m)) = true := by decide
  rcases hn with rfl | rfl | rfl
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (h2 a b) m hm)
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (h3 a b) m hm)
  · exact List.mem_of_elem_eq_true (List.all_eq_true.mp (h4 a b) m hm)

/-! ## 2. Graph Tips, 4-Cycles, `validCode`, and `Aut(G_g)` -/

def findEdge (g : Fin 22) (u v : Fin 7) : Option (Fin 11) :=
  let a := if u.val < v.val then u else v
  let b := if u.val < v.val then v else u
  (List.finRange 11).find? fun e => edgeEnds g e == (a, b)

/-- Every tip `(v, u0, u1, e0, e1, eb)` in graph `g` (`u0 < u1`, `eb` opposite edge). -/
def tipInfo (g : Fin 22) : List (Fin 7 × Fin 7 × Fin 7 × Fin 11 × Fin 11 × Fin 11) :=
  (List.finRange 7).filterMap fun v =>
    match incEdges g v with
    | [e0, e1] =>
      let n0 := if (edgeEnds g e0).1 == v then (edgeEnds g e0).2 else (edgeEnds g e0).1
      let n1 := if (edgeEnds g e1).1 == v then (edgeEnds g e1).2 else (edgeEnds g e1).1
      let (u0, u1, f0, f1) := if n0.val < n1.val then (n0, n1, e0, e1) else (n1, n0, e1, e0)
      match findEdge g u0 u1 with
      | some eb => some (v, u0, u1, f0, f1, eb)
      | none => none
    | _ => none

lemma tipInfo_sound :
    ∀ g : Fin 22, ∀ t ∈ tipInfo g,
      let (v, u0, u1, e0, e1, eb) := t
      v ≠ u0 ∧ v ≠ u1 ∧ u0 < u1 ∧
      ((edgeEnds g e0 = (v, u0) ∨ edgeEnds g e0 = (u0, v)) ∧
       (edgeEnds g e1 = (v, u1) ∨ edgeEnds g e1 = (u1, v)) ∧
       edgeEnds g eb = (u0, u1) ∧
       (incEdges g v = [e0, e1] ∨ incEdges g v = [e1, e0])) := by
  decide

lemma tipInfo_nonTip_deg_le_4 :
    ∀ g : Fin 22, ∀ v : Fin 7,
      ((incEdges g v).filter fun e =>
        !((tipInfo g).any fun (_, _, _, e0, e1, _) => e == e0 || e == e1)).length ≤ 4 := by
  decide

/-- Every 4-cycle `(a, b, c, d, eac, ead, ebc, ebd)` in graph `g`. -/
def squareInfo (g : Fin 22) :
    List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
  (List.finRange 7).flatMap fun a =>
    (List.finRange 7).flatMap fun b =>
      if a.val < b.val then
        (List.finRange 7).flatMap fun c =>
          if c != a && c != b then
            (List.finRange 7).filterMap fun d =>
              if c.val < d.val && d != a && d != b then
                match findEdge g a c, findEdge g a d, findEdge g b c, findEdge g b d with
                | some eac, some ead, some ebc, some ebd =>
                  some (a, b, c, d, eac, ead, ebc, ebd)
                | _, _, _, _ => none
              else none
          else []
      else []

lemma squareInfo_sound :
    ∀ g : Fin 22, ∀ s ∈ squareInfo g,
      let (a, b, c, d, eac, ead, ebc, ebd) := s
      a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      (edgeEnds g eac = (a, c) ∨ edgeEnds g eac = (c, a)) ∧
      (edgeEnds g ead = (a, d) ∨ edgeEnds g ead = (d, a)) ∧
      (edgeEnds g ebc = (b, c) ∨ edgeEnds g ebc = (c, b)) ∧
      (edgeEnds g ebd = (b, d) ∨ edgeEnds g ebd = (d, b)) := by
  decide

def tipOK (g : Fin 22) (code : ℕ) : Bool :=
  (tipInfo g).all fun (_, _, _, e0, e1, eb) =>
    let l0 := edgeLab code e0
    l0 != 0 && l0 == edgeLab code e1 && edgeLab code eb == 0

def squareOK (g : Fin 22) (code : ℕ) : Bool :=
  (squareInfo g).all fun (_, _, _, _, e0, e1, e2, e3) =>
    let l0 := edgeLab code e0
    !(l0 != 0 && l0 == edgeLab code e1 && l0 == edgeLab code e2 && l0 == edgeLab code e3)

def degBookOK (g : Fin 22) (code : ℕ) : Bool :=
  let ctx := mkCodeCtx g code
  (List.finRange 7).all fun v =>
    let nf := (ctx.freeE v).length
    let a := !(ctx.f1E v).isEmpty
    let b := !(ctx.f2E v).isEmpty
    match nf with
    | 0 => a != b
    | 1 => a && b
    | 2 => a || b
    | 3 => true
    | 4 => true
    | _ => false

def validCode (g : Fin 22) (code : ℕ) : Bool :=
  tipOK g code && squareOK g code && degBookOK g code

lemma tipOK_freeE_le_4 (g : Fin 22) (code : ℕ) (htip : tipOK g code = true) (v : Fin 7) :
    ((mkCodeCtx g code).freeE v).length ≤ 4 := by
  have hsub : ∀ e ∈ (mkCodeCtx g code).freeE v,
      e ∈ (incEdges g v).filter fun e =>
        !((tipInfo g).any fun (_, _, _, e0, e1, _) => e == e0 || e == e1) := by
    intro e he
    simp only [mkCodeCtx, List.mem_filter, beq_iff_eq] at he
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false]
    refine ⟨he.1, fun t ht => ?_⟩
    rcases t with ⟨tv, tu0, tu1, e0, e1, eb⟩
    have htok := List.all_eq_true.mp htip (tv, tu0, tu1, e0, e1, eb) ht
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htok
    simp only [Bool.or_eq_true, beq_iff_eq, not_or]
    exact ⟨fun h0 => htok.1.1 (h0 ▸ he.2), fun h1 => htok.1.1 (htok.1.2.trans (h1 ▸ he.2))⟩
  have hnd : ((mkCodeCtx g code).freeE v).Nodup :=
    ((List.nodup_finRange 11).filter _).filter _
  have hle : ((mkCodeCtx g code).freeE v).length ≤
      ((incEdges g v).filter fun e =>
        !((tipInfo g).any fun (_, _, _, e0, e1, _) => e == e0 || e == e1)).length := by
    have h1 := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
    exact h1
  exact hle.trans (tipInfo_nonTip_deg_le_4 g v)

def isAut (g : Fin 22) (σ : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all (fun y => (List.finRange 7).any fun x => σ x == y) &&
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      if a.val < b.val then
        let sa := σ a; let sb := σ b
        let u := if sa.val < sb.val then sa else sb
        let v := if sa.val < sb.val then sb else sa
        (canonMask g).testBit (pairIdx u.val v.val) == (canonMask g).testBit (pairIdx a.val b.val)
      else true

def autEdge (g : Fin 22) (σ : Fin 7 → Fin 7) (e : Fin 11) : Fin 11 :=
  let (a, b) := edgeEnds g e
  (findEdge g (σ a) (σ b)).getD 0

def flipLab (flip : Bool) (c : ℕ) : ℕ :=
  if !flip || c == 0 then c else 3 - c

def applyAutCode (g : Fin 22) (σ : Fin 7 → Fin 7) (flip : Bool) (code : ℕ) : ℕ :=
  let l (e : Fin 11) := flipLab flip (edgeLab code (autEdge g σ e))
  l 0 + 3 * (l 1 + 3 * (l 2 + 3 * (l 3 + 3 * (l 4 + 3 * (l 5 +
    3 * (l 6 + 3 * (l 7 + 3 * (l 8 + 3 * (l 9 + 3 * l 10)))))))))

lemma base3_digit (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ)
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (h3 : a3 < 3) (h4 : a4 < 3)
    (h5 : a5 < 3) (h6 : a6 < 3) (h7 : a7 < 3) (h8 : a8 < 3) (h9 : a9 < 3) (h10 : a10 < 3)
    (e : Fin 11) :
    ((a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * (a4 + 3 * (a5 +
      3 * (a6 + 3 * (a7 + 3 * (a8 + 3 * (a9 + 3 * a10)))))))))) / pow3 e.val) % 3 =
      ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] e := by
  fin_cases e <;> dsimp [pow3] <;> omega

lemma edgeLab_applyAutCode (g : Fin 22) (σ : Fin 7 → Fin 7) (flip : Bool) (code : ℕ) (e : Fin 11) :
    edgeLab (applyAutCode g σ flip code) e = flipLab flip (edgeLab code (autEdge g σ e)) := by
  let f (k : Fin 11) : ℕ := flipLab flip (edgeLab code (autEdge g σ k))
  have hlt (k : Fin 11) : f k < 3 := by
    dsimp only [f, flipLab, edgeLab]
    have hmod : (code / pow3 (autEdge g σ k).val) % 3 < 3 := Nat.mod_lt _ (by omega)
    cases flip
    · simp only [Bool.not_false, Bool.true_or, ↓reduceIte]; exact hmod
    · simp only [Bool.not_true, Bool.false_or]
      by_cases hx : (code / pow3 (autEdge g σ k).val) % 3 = 0
      · simp [hx]
      · simp [hx]; omega
  have h := base3_digit (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10)
    (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4) (hlt 5) (hlt 6) (hlt 7) (hlt 8) (hlt 9) (hlt 10) e
  have hvec : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10] e = f e := by
    fin_cases e <;> rfl
  rw [hvec] at h
  exact h

def checkPow3 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, c => f c
  | n + 1, c =>
    let c3 := 3 * c
    checkPow3 f n c3 && checkPow3 f n (c3 + 1) && checkPow3 f n (c3 + 2)

lemma checkPow3_sound {f : ℕ → Bool} :
    ∀ (n base : ℕ), checkPow3 f n base = true →
      ∀ r < pow3 n, f (base * pow3 n + r) = true
  | 0, base, h, r, hr => by
    simp only [pow3] at hr ⊢
    have : r = 0 := by omega
    subst this; simpa [checkPow3] using h
  | n + 1, base, h, r, hr => by
    simp only [checkPow3, Bool.and_eq_true] at h
    simp only [pow3] at hr ⊢
    have hpn : 0 < pow3 n := by
      clear h hr; induction n with | zero => decide | succ m ih => simp [pow3]; omega
    by_cases h1 : r < pow3 n
    · have := checkPow3_sound n (3 * base) h.1.1 r h1
      rwa [show 3 * base * pow3 n + r = base * (3 * pow3 n) + r by ring] at this
    · by_cases h2 : r < 2 * pow3 n
      · have := checkPow3_sound n (3 * base + 1) h.1.2 (r - pow3 n) (by omega)
        rwa [show (3 * base + 1) * pow3 n + (r - pow3 n) = base * (3 * pow3 n) + r by
          have : pow3 n ≤ r := by omega
          zify [this]; ring] at this
      · have := checkPow3_sound n (3 * base + 2) h.2 (r - 2 * pow3 n) (by omega)
        rwa [show (3 * base + 2) * pow3 n + (r - 2 * pow3 n) = base * (3 * pow3 n) + r by
          have : 2 * pow3 n ≤ r := by omega
          zify [this]; ring] at this

def codeBitset (codes : List ℕ) : ℕ :=
  codes.foldl (fun acc c => acc ||| (1 <<< c)) 0

lemma mem_of_codeBitset {codes : List ℕ} {c : ℕ} (h : (codeBitset codes).testBit c = true) :
    c ∈ codes := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a x => a ||| (1 <<< x)) acc).testBit c = true →
        acc.testBit c = true ∨ c ∈ l := by
    intro l
    induction l with
    | nil => intro acc h0; exact .inl h0
    | cons x tl ih =>
      intro acc h0
      rw [List.foldl_cons] at h0
      rcases ih (acc ||| (1 <<< x)) h0 with h1 | h2
      · rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true] at h1
        rcases h1 with hacc | hx
        · exact .inl hacc
        · exact .inr (by rw [of_decide_eq_true hx]; exact List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem x h2)
  rcases haux codes 0 h with h0 | hmem
  · simp at h0
  · exact hmem

/-! ## 3. Exact 12 Analytic Exception Table & Zero-Allocation Stream Cert Verifier -/

def isAnalytic (g : Fin 22) (code : ℕ) (m : Fin 7 → ℕ) (id : ℕ) : Bool :=
  let eqM (a0 a1 a2 a3 a4 a5 a6 : ℕ) : Bool :=
    m 0 == a0 && m 1 == a1 && m 2 == a2 && m 3 == a3 && m 4 == a4 && m 5 == a5 && m 6 == a6
  match id with
  | 0  => g.val == 0  && code == 729   && eqM 232 232 14 14 232 232 60072
  | 1  => g.val == 0  && code == 729   && eqM 232 232 14 14 232 232 60616
  | 2  => g.val == 1  && code == 61330 && eqM 1 14 14 232 1 1 254
  | 3  => g.val == 2  && code == 3267  && eqM 232 1 1 232 14 14 14
  | 4  => g.val == 2  && code == 65583 && eqM 232 0 0 232 2 2 8
  | 5  => g.val == 10 && code == 4     && eqM 1 232 232 232 232 232 232
  | 6  => g.val == 10 && code == 17    && eqM 0 14 232 14 232 232 232
  | 7  => g.val == 11 && code == 35    && eqM 0 14 232 232 14 232 232
  | 8  => g.val == 19 && code == 364   && eqM 1 1 1 14 232 14 236
  | 9  => g.val == 19 && code == 364   && eqM 1 1 1 14 232 14 254
  | 10 => g.val == 21 && code == 364   && eqM 1 1 1 14 14 232 248
  | 11 => g.val == 21 && code == 364   && eqM 1 1 1 14 14 232 254
  | _  => false

/-- Unpack and verify a 78-bit packed `d0` wire certificate (`si, sj, c0..c6`). -/
def checkPackedWire (ctx : CodeCtx) (m : Fin 7 → ℕ) (w : ℕ) : Bool :=
  let si := w &&& 15
  let sj := (w >>> 4) &&& 15
  if h : si < sj ∧ sj < 11 then
    let pair := syncPair ctx m ⟨si, by omega⟩ ⟨sj, h.2⟩ h.1
    let c0 := (w >>> 8) &&& 1023
    let c1 := (w >>> 18) &&& 1023
    let c2 := (w >>> 28) &&& 1023
    let c3 := (w >>> 38) &&& 1023
    let c4 := (w >>> 48) &&& 1023
    let c5 := (w >>> 58) &&& 1023
    let c6 := (w >>> 68) &&& 1023
    fvalid7 c0 c1 c2 c3 c4 c5 c6 pair.1 pair.2
  else false

noncomputable section

theorem checkPackedWire_sound {p : Bias} {t : Tab} {wR : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t wR g code m flip)
    {w : ℕ} (h : checkPackedWire (mkCodeCtx g code) m w = true) : False := by
  by_cases hlt : (w &&& 15) < ((w >>> 4) &&& 15) ∧ ((w >>> 4) &&& 15) < 11
  · simp only [checkPackedWire, dif_pos hlt] at h
    exact S.proof7_false (si := ⟨w &&& 15, by omega⟩) (sj := ⟨(w >>> 4) &&& 15, hlt.2⟩) hlt.1
      (P := .wire ((w >>> 8) &&& 1023) ((w >>> 18) &&& 1023) ((w >>> 28) &&& 1023)
        ((w >>> 38) &&& 1023) ((w >>> 48) &&& 1023) ((w >>> 58) &&& 1023) ((w >>> 68) &&& 1023)) h
  · simp only [checkPackedWire, dif_neg hlt] at h
    exact Bool.false_ne_true h

end

structure CodeCertEntry where
  code   : ℕ
  wires  : List ℕ
  extras : List TableCert

def stepList (l : List ℕ)
    (body : ℕ → List ℕ × List TableCert → Option (List ℕ × List TableCert))
    (st : List ℕ × List TableCert) : Option (List ℕ × List TableCert) :=
  match l with
  | [] => some st
  | a :: tl =>
    match body a st with
    | none => none
    | some st' => stepList tl body st'

lemma stepList_sound {l : List ℕ}
    {body : ℕ → List ℕ × List TableCert → Option (List ℕ × List TableCert)}
    {st st' : List ℕ × List TableCert} (h : stepList l body st = some st') :
    ∀ a ∈ l, ∃ s1 s2, body a s1 = some s2 := by
  induction l generalizing st with
  | nil => intro a ha; simp at ha
  | cons x tl ih =>
    intro a ha
    simp only [stepList] at h
    cases hb : body x st with
    | none => rw [hb] at h; simp at h
    | some s1 =>
      rw [hb] at h
      rcases List.mem_cons.mp ha with rfl | htl
      · exact ⟨st, s1, hb⟩
      · exact ih h a htl

def checkOneM (g : Fin 22) (code : ℕ) (ctx : CodeCtx) (m : Fin 7 → ℕ)
    (st : List ℕ × List TableCert) : Option (List ℕ × List TableCert) :=
  match st.1 with
  | [] => none
  | w :: ws' =>
    if w != 0 then
      if checkPackedWire ctx m w then some (ws', st.2) else none
    else
      match st.2 with
      | [] => none
      | c :: ex' =>
        match c with
        | .analytic id => if isAnalytic g code m id then some (ws', ex') else none
        | _ => if checkTableCert ctx m c then some (ws', ex') else none

def bookAt (ctx : CodeCtx) (v : Fin 7) : List ℕ :=
  fastBook (ctx.freeE v).length (!(ctx.f1E v).isEmpty) (!(ctx.f2E v).isEmpty)

def checkEntry (g : Fin 22) (ent : CodeCertEntry) : Bool :=
  let ctx := mkCodeCtx g ent.code
  let b0 := bookAt ctx 0; let b1 := bookAt ctx 1; let b2 := bookAt ctx 2
  let b3 := bookAt ctx 3; let b4 := bookAt ctx 4; let b5 := bookAt ctx 5; let b6 := bookAt ctx 6
  let res :=
    stepList b0 (fun m0 =>
    stepList b1 (fun m1 =>
    stepList b2 (fun m2 =>
    stepList b3 (fun m3 =>
    stepList b4 (fun m4 =>
    stepList b5 (fun m5 =>
    stepList b6 (fun m6 =>
      checkOneM g ent.code ctx ![m0, m1, m2, m3, m4, m5, m6]))))))) (ent.wires, ent.extras)
  res.isSome

noncomputable section

theorem checkEntry_sound {p : Bias} {t : Tab} {wR : ℝ} {g : Fin 22} {ent : CodeCertEntry}
    {m : Fin 7 → ℕ} {flip : Bool}
    (S : ElevenSpec p t wR g ent.code m flip)
    (hmem : ∀ v : Fin 7, m v ∈ bookAt (mkCodeCtx g ent.code) v)
    (hok : checkEntry g ent = true) :
    ∃ id : ℕ, isAnalytic g ent.code m id = true := by
  dsimp only [checkEntry] at hok
  obtain ⟨s0, hres⟩ := Option.isSome_iff_exists.mp hok
  obtain ⟨a0, b0, h0⟩ := stepList_sound hres (m 0) (hmem 0)
  obtain ⟨a1, b1, h1⟩ := stepList_sound h0 (m 1) (hmem 1)
  obtain ⟨a2, b2, h2⟩ := stepList_sound h1 (m 2) (hmem 2)
  obtain ⟨a3, b3, h3⟩ := stepList_sound h2 (m 3) (hmem 3)
  obtain ⟨a4, b4, h4⟩ := stepList_sound h3 (m 4) (hmem 4)
  obtain ⟨a5, b5, h5⟩ := stepList_sound h4 (m 5) (hmem 5)
  obtain ⟨s1, s2, h6⟩ := stepList_sound h5 (m 6) (hmem 6)
  have hmeq : ![m 0, m 1, m 2, m 3, m 4, m 5, m 6] = m := by
    funext i; fin_cases i <;> rfl
  rw [hmeq] at h6
  unfold checkOneM at h6
  cases hws : s1.1 with
  | nil => rw [hws] at h6; simp at h6
  | cons w ws' =>
    rw [hws] at h6
    dsimp only at h6
    by_cases hw0 : w ≠ 0
    · have hne : (w != 0) = true := bne_iff_ne.mpr hw0
      rw [if_pos hne] at h6
      cases hpw : checkPackedWire (mkCodeCtx g ent.code) m w
      · rw [hpw] at h6; simp at h6
      · exact (checkPackedWire_sound S hpw).elim
    · have hne : (w != 0) = false := by
        have hw0' : w = 0 := Classical.not_not.mp hw0
        subst hw0'; rfl
      rw [if_neg (by simp [hne])] at h6
      cases hex : s1.2 with
      | nil => rw [hex] at h6; simp at h6
      | cons c ex' =>
        rw [hex] at h6
        dsimp only at h6
        cases c with
        | analytic id =>
          dsimp only at h6
          cases ha : isAnalytic g ent.code m id
          · rw [ha] at h6; simp at h6
          · exact ⟨id, ha⟩
        | wire si sj c0 c1 c2 c3 c4 c5 c6 =>
          dsimp only at h6
          cases hc : checkTableCert (mkCodeCtx g ent.code) m (.wire si sj c0 c1 c2 c3 c4 c5 c6)
          · rw [hc] at h6; simp at h6
          · exact (checkTableCert_sound S hc).elim
        | proof si sj P =>
          dsimp only at h6
          cases hc : checkTableCert (mkCodeCtx g ent.code) m (.proof si sj P)
          · rw [hc] at h6; simp at h6
          · exact (checkTableCert_sound S hc).elim
        | cycle steps =>
          dsimp only at h6
          cases hc : checkTableCert (mkCodeCtx g ent.code) m (.cycle steps)
          · rw [hc] at h6; simp at h6
          · exact (checkTableCert_sound S hc).elim

end

/-! ## 4. Fast Precomputed Graph Verifier (`FastGraph`, `checkCodeDFS`, `checkEntryFast`) -/

/-- Precomputed flat graph tables (edge indices as `ℕ < 11`), built once per graph `g`. -/
structure FastGraph where
  inc0 : List ℕ
  inc1 : List ℕ
  inc2 : List ℕ
  inc3 : List ℕ
  inc4 : List ℕ
  inc5 : List ℕ
  inc6 : List ℕ
  tipsAt  : Fin 11 → List (ℕ × ℕ × ℕ)
  sqsAt   : Fin 11 → List (ℕ × ℕ × ℕ × ℕ)
  vertsAt : Fin 11 → List (List ℕ)

def fastGraphOK (g : Fin 22) (fg : FastGraph) : Bool :=
  fg.inc0 == (incEdges g 0).map Fin.val &&
  fg.inc1 == (incEdges g 1).map Fin.val &&
  fg.inc2 == (incEdges g 2).map Fin.val &&
  fg.inc3 == (incEdges g 3).map Fin.val &&
  fg.inc4 == (incEdges g 4).map Fin.val &&
  fg.inc5 == (incEdges g 5).map Fin.val &&
  fg.inc6 == (incEdges g 6).map Fin.val &&
  (List.finRange 11).all (fun e =>
    (fg.tipsAt e).all (fun (e0, e1, eb) =>
      e0 ≤ e.val && e1 ≤ e.val && eb ≤ e.val &&
      (tipInfo g).any (fun (_, _, _, t0, t1, tb) => t0.val == e0 && t1.val == e1 && tb.val == eb)) &&
    (fg.sqsAt e).all (fun (e0, e1, e2, e3) =>
      e0 ≤ e.val && e1 ≤ e.val && e2 ≤ e.val && e3 ≤ e.val &&
      (squareInfo g).any (fun (_, _, _, _, s0, s1, s2, s3) =>
        s0.val == e0 && s1.val == e1 && s2.val == e2 && s3.val == e3)) &&
    (fg.vertsAt e).all (fun incL =>
      incL.all (fun k => k ≤ e.val) &&
      (List.finRange 7).any (fun v => (incEdges g v).map Fin.val == incL)))

def labsOf (code : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => labsOf code k ||| (((code / pow3 k) % 3) <<< (2 * k))

private lemma labsOf_testBit (code : ℕ) : ∀ (k i : ℕ),
    (labsOf code k).testBit i =
      (decide (i / 2 < k) && ((code / pow3 (i / 2)) % 3).testBit (i % 2))
  | 0, i => by simp [labsOf]
  | k + 1, i => by
    simp only [labsOf, Nat.testBit_or, labsOf_testBit code k i, Nat.testBit_shiftLeft]
    by_cases hlt : i / 2 < k
    · have h1 : i / 2 < k + 1 := by omega
      have h2 : ¬(2 * k ≤ i) := by omega
      simp [hlt, h1, h2]
    · by_cases heq : i / 2 = k
      · have h2 : 2 * k ≤ i := by omega
        have hsub : i - 2 * k = i % 2 := by omega
        simp [h2, heq, hsub]
      · have h1 : ¬(i / 2 < k + 1) := by omega
        have h2 : 2 * k ≤ i := by omega
        have hge2 : 2 ≤ i - 2 * k := by omega
        have hlt4 : (code / pow3 k) % 3 < 2 ^ (i - 2 * k) := by
          have hm : (code / pow3 k) % 3 < 3 := Nat.mod_lt _ (by omega)
          have hp : 4 ≤ 2 ^ (i - 2 * k) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge2; simpa using this
          omega
        simp [hlt, h1, h2, Nat.testBit_lt_two_pow hlt4]

lemma labsOf_get (code k j : ℕ) (hjk : j < k) :
    ((labsOf code k) >>> (2 * j)) &&& 3 = (code / pow3 j) % 3 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight, labsOf_testBit]
  by_cases hb : b < 2
  · have hdiv : (2 * j + b) / 2 = j := by omega
    have hmod : (2 * j + b) % 2 = b := by omega
    have h3 : (3 : ℕ).testBit b = true := by interval_cases b <;> rfl
    simp [hdiv, hmod, hjk, h3]
  · have h3 : (3 : ℕ).testBit b = false := by
      apply Nat.testBit_lt_two_pow
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ b)
      omega
    have hm : ((code / pow3 j) % 3).testBit b = false := by
      apply Nat.testBit_lt_two_pow
      have hlt : (code / pow3 j) % 3 < 3 := Nat.mod_lt _ (by omega)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ b)
      omega
    simp [h3, hm]

def degListScan (labs : ℕ) : List ℕ → ℕ → Bool → Bool → Bool
  | [], nf, a, b =>
    match nf with
    | 0 => a != b
    | 1 => a && b
    | 2 => a || b
    | 3 => true
    | 4 => true
    | _ => false
  | e :: es, nf, a, b =>
    let l := (labs >>> (2 * e)) &&& 3
    if l == 0 then degListScan labs es (nf + 1) a b
    else if l == 1 then degListScan labs es nf true b
    else degListScan labs es nf a true

private lemma degListScan_eq (code labs : ℕ) :
    ∀ (es : List (Fin 11)) (nf0 : ℕ) (a0 b0 : Bool),
      (∀ e ∈ es, ((labs >>> (2 * e.val)) &&& 3) = edgeLab code e) →
      degListScan labs (es.map Fin.val) nf0 a0 b0 =
        (let nf := nf0 + (es.filter fun e => edgeLab code e == 0).length
         let a := a0 || !(es.filter fun e => edgeLab code e == 1).isEmpty
         let b := b0 || !(es.filter fun e => edgeLab code e == 2).isEmpty
         match nf with
         | 0 => a != b
         | 1 => a && b
         | 2 => a || b
         | 3 => true
         | 4 => true
         | _ => false)
  | [], nf0, a0, b0, _ => by simp [degListScan]
  | e :: tl, nf0, a0, b0, hall => by
    have he := hall e List.mem_cons_self
    have htl : ∀ x ∈ tl, ((labs >>> (2 * x.val)) &&& 3) = edgeLab code x :=
      fun x hx => hall x (List.mem_cons_of_mem e hx)
    have hlt : edgeLab code e < 3 := Nat.mod_lt _ (by omega)
    simp only [List.map_cons, degListScan, he]
    interval_cases hl : edgeLab code e
    · simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons, hl,
        show (0 == 1) = false from rfl, show (0 == 2) = false from rfl,
        Bool.false_eq_true, List.length_cons]
      rw [degListScan_eq code labs tl (nf0 + 1) a0 b0 htl]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte,
        Bool.false_eq_true, List.filter_cons, hl, show (1 == 2) = false from rfl,
        List.isEmpty_cons, Bool.not_false, Bool.or_true]
      rw [degListScan_eq code labs tl nf0 true b0 htl]
      simp only [Bool.true_or]
    · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.filter_cons, hl,
        List.isEmpty_cons, Bool.not_false, Bool.or_true]
      rw [degListScan_eq code labs tl nf0 a0 true htl]
      simp only [Bool.true_or, Bool.or_true]

def stepPruneOK (fg : FastGraph) (e : Fin 11) (labs : ℕ) : Bool :=
  (fg.tipsAt e).all (fun (e0, e1, eb) =>
    let l0 := (labs >>> (2 * e0)) &&& 3
    l0 != 0 && l0 == ((labs >>> (2 * e1)) &&& 3) && ((labs >>> (2 * eb)) &&& 3) == 0) &&
  (fg.sqsAt e).all (fun (e0, e1, e2, e3) =>
    let l0 := (labs >>> (2 * e0)) &&& 3
    !(l0 != 0 && l0 == ((labs >>> (2 * e1)) &&& 3) &&
      l0 == ((labs >>> (2 * e2)) &&& 3) && l0 == ((labs >>> (2 * e3)) &&& 3))) &&
  (fg.vertsAt e).all (fun incL => degListScan labs incL 0 false false)

private lemma stepPruneOK_of_valid {g : Fin 22} {fg : FastGraph} {code : ℕ}
    (hfg : fastGraphOK g fg = true) (hval : validCode g code = true) (e : Fin 11) :
    stepPruneOK fg e (labsOf code (e.val + 1)) = true := by
  simp only [validCode, Bool.and_eq_true] at hval
  obtain ⟨⟨htip, hsq⟩, hdeg⟩ := hval
  simp only [fastGraphOK, Bool.and_eq_true] at hfg
  have he_ok := List.all_eq_true.mp hfg.2 e (List.mem_finRange e)
  simp only [Bool.and_eq_true] at he_ok
  obtain ⟨⟨ht_ok, hs_ok⟩, hv_ok⟩ := he_ok
  unfold stepPruneOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun ⟨e0, e1, eb⟩ hmem => ?_
    have h1 := List.all_eq_true.mp ht_ok (e0, e1, eb) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨he0, he1⟩, heb⟩, hany⟩ := h1
    obtain ⟨⟨v, u0, u1, t0, t1, tb⟩, htm, hteq⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hteq
    obtain ⟨⟨ht0, ht1⟩, htb⟩ := hteq
    have htk := List.all_eq_true.mp htip (v, u0, u1, t0, t1, tb) htm
    rw [labsOf_get code (e.val + 1) e0 (by omega), labsOf_get code (e.val + 1) e1 (by omega),
      labsOf_get code (e.val + 1) eb (by omega), ← ht0, ← ht1, ← htb]
    exact htk
  · refine List.all_eq_true.mpr fun ⟨e0, e1, e2, e3⟩ hmem => ?_
    have h1 := List.all_eq_true.mp hs_ok (e0, e1, e2, e3) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, hany⟩ := h1
    obtain ⟨⟨a, b, c, d, s0, s1, s2, s3⟩, hsm, hseq⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hseq
    obtain ⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩ := hseq
    have hsk := List.all_eq_true.mp hsq (a, b, c, d, s0, s1, s2, s3) hsm
    rw [labsOf_get code (e.val + 1) e0 (by omega), labsOf_get code (e.val + 1) e1 (by omega),
      labsOf_get code (e.val + 1) e2 (by omega), labsOf_get code (e.val + 1) e3 (by omega),
      ← hs0, ← hs1, ← hs2, ← hs3]
    exact hsk
  · refine List.all_eq_true.mpr fun incL hmem => ?_
    have h1 := List.all_eq_true.mp hv_ok incL hmem
    simp only [Bool.and_eq_true] at h1
    obtain ⟨hle, hany⟩ := h1
    obtain ⟨v, _, hv_eq⟩ := List.any_eq_true.mp hany
    rw [beq_iff_eq] at hv_eq
    rw [← hv_eq]
    have hall : ∀ x ∈ incEdges g v,
        ((labsOf code (e.val + 1) >>> (2 * x.val)) &&& 3) = edgeLab code x := by
      intro x hx
      have hxm : x.val ∈ incL := hv_eq ▸ List.mem_map_of_mem hx
      have hxk : x.val ≤ e.val := decide_eq_true_eq.mp (List.all_eq_true.mp hle x.val hxm)
      exact labsOf_get code (e.val + 1) x.val (by omega)
    rw [degListScan_eq code _ (incEdges g v) 0 false false hall]
    simpa [degBookOK, mkCodeCtx] using List.all_eq_true.mp hdeg v (List.mem_finRange v)

def checkCodeDFS (fg : FastGraph) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, labs => leaf labs
  | rem + 1, labs =>
    let e := 10 - rem
    if h : e < 11 then
      let sh := 2 * e
      let l0 := labs
      let ok0 := !stepPruneOK fg ⟨e, h⟩ l0 || checkCodeDFS fg leaf rem l0
      let l1 := labs ||| (1 <<< sh)
      let ok1 := !stepPruneOK fg ⟨e, h⟩ l1 || checkCodeDFS fg leaf rem l1
      let l2 := labs ||| (2 <<< sh)
      let ok2 := !stepPruneOK fg ⟨e, h⟩ l2 || checkCodeDFS fg leaf rem l2
      ok0 && ok1 && ok2
    else true

lemma checkCodeDFS_sound {g : Fin 22} {fg : FastGraph} {leaf : ℕ → Bool}
    (hfg : fastGraphOK g fg = true)
    (hdfs : checkCodeDFS fg leaf 11 0 = true) :
    ∀ code, validCode g code = true → leaf (labsOf code 11) = true := by
  intro code hval
  have hrec : ∀ rem : ℕ, rem ≤ 11 →
      checkCodeDFS fg leaf rem (labsOf code (11 - rem)) = true →
      leaf (labsOf code 11) = true := by
    intro rem
    induction rem with
    | zero => intro _ h; exact h
    | succ r ih =>
      intro hr h
      have he_lt : 10 - r < 11 := by omega
      have hsub : 11 - (r + 1) = 10 - r := by omega
      have hsub' : 11 - r = (10 - r) + 1 := by omega
      simp only [checkCodeDFS, dif_pos he_lt, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hstep := stepPruneOK_of_valid hfg hval ⟨10 - r, he_lt⟩
      have hdigit_lt : (code / pow3 (10 - r)) % 3 < 3 := Nat.mod_lt _ (by omega)
      have hnext : labsOf code (11 - r) =
          labsOf code (10 - r) ||| (((code / pow3 (10 - r)) % 3) <<< (2 * (10 - r))) := by
        rw [hsub']; rfl
      rw [hsub] at h0 h1 h2
      apply ih (by omega)
      rw [hnext]
      interval_cases hd : (code / pow3 (10 - r)) % 3
      · rw [Nat.zero_shiftLeft, Nat.or_zero]
        rw [show labsOf code (10 - r + 1) = labsOf code (10 - r) by
          simp [labsOf, hd]] at hstep
        rcases h0 with hf | hok
        · rw [hstep] at hf; cases hf
        · exact hok
      · rw [show labsOf code (10 - r + 1) = labsOf code (10 - r) ||| (1 <<< (2 * (10 - r))) by
          simp [labsOf, hd]] at hstep
        rcases h1 with hf | hok
        · rw [hstep] at hf; cases hf
        · exact hok
      · rw [show labsOf code (10 - r + 1) = labsOf code (10 - r) ||| (2 <<< (2 * (10 - r))) by
          simp [labsOf, hd]] at hstep
        rcases h2 with hf | hok
        · rw [hstep] at hf; cases hf
        · exact hok
  exact hrec 11 (le_refl 11) hdfs

structure AutEdgeTuple where
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ
  p8 : ℕ
  p9 : ℕ
  p10 : ℕ

def applyEpF (ep : AutEdgeTuple) (labs : ℕ) : ℕ :=
  let g (p : ℕ) := (labs >>> (2 * p)) &&& 3
  g ep.p0 + 3 * (g ep.p1 + 3 * (g ep.p2 + 3 * (g ep.p3 + 3 * (g ep.p4 + 3 * (g ep.p5 +
    3 * (g ep.p6 + 3 * (g ep.p7 + 3 * (g ep.p8 + 3 * (g ep.p9 + 3 * g ep.p10)))))))))

def applyEpT (ep : AutEdgeTuple) (labs : ℕ) : ℕ :=
  let g (p : ℕ) := let c := (labs >>> (2 * p)) &&& 3; if c == 0 then 0 else 3 - c
  g ep.p0 + 3 * (g ep.p1 + 3 * (g ep.p2 + 3 * (g ep.p3 + 3 * (g ep.p4 + 3 * (g ep.p5 +
    3 * (g ep.p6 + 3 * (g ep.p7 + 3 * (g ep.p8 + 3 * (g ep.p9 + 3 * g ep.p10)))))))))

def autEpMatches (g : Fin 22) (σ : Fin 7 → Fin 7) (ep : AutEdgeTuple) : Bool :=
  ep.p0 == (autEdge g σ 0).val && ep.p1 == (autEdge g σ 1).val &&
  ep.p2 == (autEdge g σ 2).val && ep.p3 == (autEdge g σ 3).val &&
  ep.p4 == (autEdge g σ 4).val && ep.p5 == (autEdge g σ 5).val &&
  ep.p6 == (autEdge g σ 6).val && ep.p7 == (autEdge g σ 7).val &&
  ep.p8 == (autEdge g σ 8).val && ep.p9 == (autEdge g σ 9).val &&
  ep.p10 == (autEdge g σ 10).val

def autEpsOK (g : Fin 22) (auts : List (Fin 7 → Fin 7)) (eps : List AutEdgeTuple) : Bool :=
  eps.all fun ep => auts.any fun σ => autEpMatches g σ ep

private lemma applyEpF_eq {g : Fin 22} {σ : Fin 7 → Fin 7} {ep : AutEdgeTuple}
    (hm : autEpMatches g σ ep = true) (code : ℕ) :
    applyEpF ep (labsOf code 11) = applyAutCode g σ false code := by
  simp only [autEpMatches, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hm
  unfold applyEpF applyAutCode
  simp only [flipLab, Bool.not_false, Bool.true_or, ↓reduceIte, edgeLab]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    labsOf_get code 11 _ (autEdge g σ 0).isLt, labsOf_get code 11 _ (autEdge g σ 1).isLt,
    labsOf_get code 11 _ (autEdge g σ 2).isLt, labsOf_get code 11 _ (autEdge g σ 3).isLt,
    labsOf_get code 11 _ (autEdge g σ 4).isLt, labsOf_get code 11 _ (autEdge g σ 5).isLt,
    labsOf_get code 11 _ (autEdge g σ 6).isLt, labsOf_get code 11 _ (autEdge g σ 7).isLt,
    labsOf_get code 11 _ (autEdge g σ 8).isLt, labsOf_get code 11 _ (autEdge g σ 9).isLt,
    labsOf_get code 11 _ (autEdge g σ 10).isLt]

private lemma applyEpT_eq {g : Fin 22} {σ : Fin 7 → Fin 7} {ep : AutEdgeTuple}
    (hm : autEpMatches g σ ep = true) (code : ℕ) :
    applyEpT ep (labsOf code 11) = applyAutCode g σ true code := by
  simp only [autEpMatches, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hm
  have h0eq (x : ℕ) : (if (x == 0) = true then 0 else 3 - x) = (if (x == 0) = true then x else 3 - x) := by
    by_cases hx : x = 0 <;> simp [hx]
  unfold applyEpT applyAutCode
  simp only [flipLab, Bool.not_true, Bool.false_or, edgeLab]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    labsOf_get code 11 _ (autEdge g σ 0).isLt, labsOf_get code 11 _ (autEdge g σ 1).isLt,
    labsOf_get code 11 _ (autEdge g σ 2).isLt, labsOf_get code 11 _ (autEdge g σ 3).isLt,
    labsOf_get code 11 _ (autEdge g σ 4).isLt, labsOf_get code 11 _ (autEdge g σ 5).isLt,
    labsOf_get code 11 _ (autEdge g σ 6).isLt, labsOf_get code 11 _ (autEdge g σ 7).isLt,
    labsOf_get code 11 _ (autEdge g σ 8).isLt, labsOf_get code 11 _ (autEdge g σ 9).isLt,
    labsOf_get code 11 _ (autEdge g σ 10).isLt]
  simp only [h0eq]

lemma fastCodeCov_sound {g : Fin 22} {fg : FastGraph}
    {auts : List (Fin 7 → Fin 7)} {eps : List AutEdgeTuple} {codeBits : ℕ}
    (hfg : fastGraphOK g fg = true)
    (heps : autEpsOK g auts eps = true)
    (hdfs : checkCodeDFS fg (fun labs =>
      eps.any fun ep =>
        codeBits.testBit (applyEpF ep labs) || codeBits.testBit (applyEpT ep labs)) 11 0 = true) :
    ∀ code, validCode g code = true →
      ∃ σ ∈ auts, ∃ flip : Bool, codeBits.testBit (applyAutCode g σ flip code) = true := by
  intro code hval
  have hleaf := checkCodeDFS_sound hfg hdfs code hval
  obtain ⟨ep, hep_mem, hbit⟩ := List.any_eq_true.mp hleaf
  have hmatch := List.all_eq_true.mp heps ep hep_mem
  obtain ⟨σ, hσ_mem, hσ_m⟩ := List.any_eq_true.mp hmatch
  rw [applyEpF_eq hσ_m code, applyEpT_eq hσ_m code, Bool.or_eq_true] at hbit
  rcases hbit with hF | hT
  · exact ⟨σ, hσ_mem, false, hF⟩
  · exact ⟨σ, hσ_mem, true, hT⟩

/-! ### Fast Flat-Context Table Verifier (`syncPairFast`, `checkEntryFast`) -/

def unpackLabs (c : ℕ) : ℕ :=
  let l0 := c % 3; let c := c / 3
  let l1 := c % 3; let c := c / 3
  let l2 := c % 3; let c := c / 3
  let l3 := c % 3; let c := c / 3
  let l4 := c % 3; let c := c / 3
  let l5 := c % 3; let c := c / 3
  let l6 := c % 3; let c := c / 3
  let l7 := c % 3; let c := c / 3
  let l8 := c % 3; let c := c / 3
  let l9 := c % 3; let l10 := (c / 3) % 3
  l0 ||| (l1 <<< 2) ||| (l2 <<< 4) ||| (l3 <<< 6) ||| (l4 <<< 8) ||| (l5 <<< 10) |||
    (l6 <<< 12) ||| (l7 <<< 14) ||| (l8 <<< 16) ||| (l9 <<< 18) ||| (l10 <<< 20)

lemma unpackLabs_eq (c : ℕ) : unpackLabs c = labsOf c 11 := by
  simp only [unpackLabs, labsOf, pow3, Nat.zero_or,
    Nat.div_one, Nat.div_div_eq_div_mul]
  rfl

def getZN : ℕ → ℕ
  | 0 => Z0 | 1 => Z1 | 2 => Z2 | 3 => Z3 | 4 => Z4
  | 5 => Z5 | 6 => Z6 | 7 => Z7 | 8 => Z8 | _ => Z9

def getON : ℕ → ℕ
  | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4
  | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | _ => O9

lemma getZN_eq (k : Idx) : getZN k.val = getZ k := by fin_cases k <;> rfl
lemma getON_eq (k : Idx) : getON k.val = getO k := by fin_cases k <;> rfl

def syncIdxN (si sj e : ℕ) : ℕ :=
  if e == sj then si else if e < sj then e else e - 1

lemma syncIdxN_eq (si sj : Fin 11) (h : si < sj) (e : Fin 11) :
    syncIdxN si.val sj.val e.val = (syncIdx si sj h e).val := by
  unfold syncIdxN syncIdx
  by_cases he : e = sj
  · subst he; simp
  · have hne : (e.val == sj.val) = false := beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne he)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, dif_neg he]
    by_cases hlt : e.val < sj.val
    · simp [hlt]
    · simp [hlt]

def fexpand1N (k0 m : ℕ) : ℕ :=
  (if m.testBit 0 then getZN k0 else 0) ||| (if m.testBit 1 then getON k0 else 0)

def fexpand2N (k0 k1 m : ℕ) : ℕ :=
  (getZN k1 &&& fexpand1N k0 m) ||| (getON k1 &&& fexpand1N k0 (m >>> 2))

def fexpand3N (k0 k1 k2 m : ℕ) : ℕ :=
  (getZN k2 &&& fexpand2N k0 k1 m) ||| (getON k2 &&& fexpand2N k0 k1 (m >>> 4))

def fexpand4N (k0 k1 k2 k3 m : ℕ) : ℕ :=
  (getZN k3 &&& fexpand3N k0 k1 k2 m) ||| (getON k3 &&& fexpand3N k0 k1 k2 (m >>> 8))

def fexpandLN (si sj : ℕ) : List ℕ → ℕ → ℕ
  | [], m => if m.testBit 0 then topBits else 0
  | [a], m => fexpand1N (syncIdxN si sj a) m
  | [a, b], m => fexpand2N (syncIdxN si sj a) (syncIdxN si sj b) m
  | [a, b, c], m => fexpand3N (syncIdxN si sj a) (syncIdxN si sj b) (syncIdxN si sj c) m
  | [a, b, c, d], m =>
    fexpand4N (syncIdxN si sj a) (syncIdxN si sj b) (syncIdxN si sj c) (syncIdxN si sj d) m
  | _, _ => 0

private lemma getZ_and_top (k : Idx) : getZ k &&& topBits = getZ k := by fin_cases k <;> rfl
private lemma getO_and_top (k : Idx) : getO k &&& topBits = getO k := by fin_cases k <;> rfl

private lemma fexpand1N_eq (k0 : Idx) (m : ℕ) :
    fexpand1N k0.val m = fexpand 1 ![k0] m := by
  unfold fexpand1N fexpand
  simp only [fexpand, Nat.shiftLeft_zero, Nat.testBit_shiftRight, Nat.add_zero, getZN_eq, getON_eq]
  change (if m.testBit 0 then getZ k0 else 0) ||| (if m.testBit 1 then getO k0 else 0) =
    (getZ k0 &&& if m.testBit 0 then topBits else 0) |||
    (getO k0 &&& if m.testBit 1 then topBits else 0)
  cases m.testBit 0 <;> cases m.testBit 1 <;> simp [getZ_and_top, getO_and_top]

private lemma fexpand2N_eq (k0 k1 : Idx) (m : ℕ) :
    fexpand2N k0.val k1.val m = fexpand 2 ![k0, k1] m := by
  unfold fexpand2N; rw [fexpand1N_eq, fexpand1N_eq, getZN_eq, getON_eq]; rfl

private lemma fexpand3N_eq (k0 k1 k2 : Idx) (m : ℕ) :
    fexpand3N k0.val k1.val k2.val m = fexpand 3 ![k0, k1, k2] m := by
  unfold fexpand3N; rw [fexpand2N_eq, fexpand2N_eq, getZN_eq, getON_eq]; rfl

private lemma fexpand4N_eq (k0 k1 k2 k3 : Idx) (m : ℕ) :
    fexpand4N k0.val k1.val k2.val k3.val m = fexpand 4 ![k0, k1, k2, k3] m := by
  unfold fexpand4N; rw [fexpand3N_eq, fexpand3N_eq, getZN_eq, getON_eq]; rfl

lemma fexpandLN_eq (si sj : Fin 11) (h : si < sj) (es : List (Fin 11)) (m : ℕ) :
    fexpandLN si.val sj.val (es.map Fin.val) m = fexpandL (es.map (syncIdx si sj h)) m := by
  match es with
  | [] => rfl
  | [a] =>
    simp only [List.map_cons, List.map_nil, fexpandLN, fexpandL, syncIdxN_eq si sj h]
    exact fexpand1N_eq _ m
  | [a, b] =>
    simp only [List.map_cons, List.map_nil, fexpandLN, fexpandL, syncIdxN_eq si sj h]
    exact fexpand2N_eq _ _ m
  | [a, b, c] =>
    simp only [List.map_cons, List.map_nil, fexpandLN, fexpandL, syncIdxN_eq si sj h]
    exact fexpand3N_eq _ _ _ m
  | [a, b, c, d] =>
    simp only [List.map_cons, List.map_nil, fexpandLN, fexpandL, syncIdxN_eq si sj h]
    exact fexpand4N_eq _ _ _ _ m
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

structure FlatCtx where
  allF1 : List ℕ
  allF2 : List ℕ
  fr0 : List ℕ
  f10 : List ℕ
  f20 : List ℕ
  fr1 : List ℕ
  f11 : List ℕ
  f21 : List ℕ
  fr2 : List ℕ
  f12 : List ℕ
  f22 : List ℕ
  fr3 : List ℕ
  f13 : List ℕ
  f23 : List ℕ
  fr4 : List ℕ
  f14 : List ℕ
  f24 : List ℕ
  fr5 : List ℕ
  f15 : List ℕ
  f25 : List ℕ
  fr6 : List ℕ
  f16 : List ℕ
  f26 : List ℕ

def filterLab (labs target : ℕ) (es : List ℕ) : List ℕ :=
  es.filter fun e => ((labs >>> (2 * e)) &&& 3) == target

def mkFlatCtx (fg : FastGraph) (code : ℕ) : FlatCtx :=
  let labs := unpackLabs code
  let allE := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  { allF1 := filterLab labs 1 allE
    allF2 := filterLab labs 2 allE
    fr0 := filterLab labs 0 fg.inc0
    f10 := filterLab labs 1 fg.inc0
    f20 := filterLab labs 2 fg.inc0
    fr1 := filterLab labs 0 fg.inc1
    f11 := filterLab labs 1 fg.inc1
    f21 := filterLab labs 2 fg.inc1
    fr2 := filterLab labs 0 fg.inc2
    f12 := filterLab labs 1 fg.inc2
    f22 := filterLab labs 2 fg.inc2
    fr3 := filterLab labs 0 fg.inc3
    f13 := filterLab labs 1 fg.inc3
    f23 := filterLab labs 2 fg.inc3
    fr4 := filterLab labs 0 fg.inc4
    f14 := filterLab labs 1 fg.inc4
    f24 := filterLab labs 2 fg.inc4
    fr5 := filterLab labs 0 fg.inc5
    f15 := filterLab labs 1 fg.inc5
    f25 := filterLab labs 2 fg.inc5
    fr6 := filterLab labs 0 fg.inc6
    f16 := filterLab labs 1 fg.inc6
    f26 := filterLab labs 2 fg.inc6 }

def syncStepFast (si sj : ℕ) (fr f1 f2 : List ℕ) (mv : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let core := fexpandLN si sj fr mv
  let trH := f2.foldl (fun acc e => acc ||| getON (syncIdxN si sj e)) 0
  let trT := f1.foldl (fun acc e => acc ||| getZN (syncIdxN si sj e)) 0
  (p.1 &&& (trH ||| core), p.2 &&& (trT ||| neg core))

def syncPairFast (fc : FlatCtx) (m0 m1 m2 m3 m4 m5 m6 si sj : ℕ) : ℕ × ℕ :=
  let H0 := fc.allF1.foldl (fun acc e => acc &&& getON (syncIdxN si sj e)) topBits
  let T0 := fc.allF2.foldl (fun acc e => acc &&& getZN (syncIdxN si sj e)) topBits
  syncStepFast si sj fc.fr6 fc.f16 fc.f26 m6
    (syncStepFast si sj fc.fr5 fc.f15 fc.f25 m5
      (syncStepFast si sj fc.fr4 fc.f14 fc.f24 m4
        (syncStepFast si sj fc.fr3 fc.f13 fc.f23 m3
          (syncStepFast si sj fc.fr2 fc.f12 fc.f22 m2
            (syncStepFast si sj fc.fr1 fc.f11 fc.f21 m1
              (syncStepFast si sj fc.fr0 fc.f10 fc.f20 m0 (H0, T0)))))))

private lemma filterLab_eq (code target : ℕ) (es : List (Fin 11)) :
    filterLab (unpackLabs code) target (es.map Fin.val) =
      (es.filter fun e => edgeLab code e == target).map Fin.val := by
  rw [unpackLabs_eq]
  induction es with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, filterLab, List.filter_cons]
    rw [labsOf_get code 11 a.val a.isLt]
    change (if edgeLab code a == target then a.val :: filterLab (labsOf code 11) target (tl.map Fin.val)
            else filterLab (labsOf code 11) target (tl.map Fin.val)) = _
    rw [ih]
    cases edgeLab code a == target <;> rfl

private lemma foldl_map_eq {α β γ : Type} (f : α → β) (g : γ → β → γ) :
    ∀ (l : List α) (init : γ),
      (l.map f).foldl g init = l.foldl (fun acc a => g acc (f a)) init
  | [], _ => rfl
  | a :: tl, init => foldl_map_eq f g tl (g init (f a))

lemma syncPairFast_eq {g : Fin 22} {fg : FastGraph} (hfg : fastGraphOK g fg = true)
    (code m0 m1 m2 m3 m4 m5 m6 : ℕ) (si sj : Fin 11) (h : si < sj) :
    syncPairFast (mkFlatCtx fg code) m0 m1 m2 m3 m4 m5 m6 si.val sj.val =
      syncPair (mkCodeCtx g code) ![m0, m1, m2, m3, m4, m5, m6] si sj h := by
  simp only [fastGraphOK, Bool.and_eq_true, beq_iff_eq] at hfg
  obtain ⟨⟨⟨⟨⟨⟨⟨hi0, hi1⟩, hi2⟩, hi3⟩, hi4⟩, hi5⟩, hi6⟩, _⟩ := hfg
  have hfr11 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) = (List.finRange 11).map Fin.val := by
    decide
  have hf_andO (es : List (Fin 11)) (init : ℕ) :
      (es.map Fin.val).foldl (fun acc e => acc &&& getON (syncIdxN si.val sj.val e)) init =
      es.foldl (fun acc e => acc &&& getO (syncIdx si sj h e)) init := by
    rw [foldl_map_eq]; congr 1; funext acc e; rw [syncIdxN_eq si sj h e, getON_eq]
  have hf_andZ (es : List (Fin 11)) (init : ℕ) :
      (es.map Fin.val).foldl (fun acc e => acc &&& getZN (syncIdxN si.val sj.val e)) init =
      es.foldl (fun acc e => acc &&& getZ (syncIdx si sj h e)) init := by
    rw [foldl_map_eq]; congr 1; funext acc e; rw [syncIdxN_eq si sj h e, getZN_eq]
  have hf_orO (es : List (Fin 11)) (init : ℕ) :
      (es.map Fin.val).foldl (fun acc e => acc ||| getON (syncIdxN si.val sj.val e)) init =
      es.foldl (fun acc e => acc ||| getO (syncIdx si sj h e)) init := by
    rw [foldl_map_eq]; congr 1; funext acc e; rw [syncIdxN_eq si sj h e, getON_eq]
  have hf_orZ (es : List (Fin 11)) (init : ℕ) :
      (es.map Fin.val).foldl (fun acc e => acc ||| getZN (syncIdxN si.val sj.val e)) init =
      es.foldl (fun acc e => acc ||| getZ (syncIdx si sj h e)) init := by
    rw [foldl_map_eq]; congr 1; funext acc e; rw [syncIdxN_eq si sj h e, getZN_eq]
  have hstep (v : Fin 7) (mv : ℕ) (p : ℕ × ℕ) (hmv : mv = ![m0, m1, m2, m3, m4, m5, m6] v) :
      syncStepFast si.val sj.val
        (filterLab (unpackLabs code) 0 ((incEdges g v).map Fin.val))
        (filterLab (unpackLabs code) 1 ((incEdges g v).map Fin.val))
        (filterLab (unpackLabs code) 2 ((incEdges g v).map Fin.val)) mv p =
      syncStep (mkCodeCtx g code) (syncIdx si sj h) ![m0, m1, m2, m3, m4, m5, m6] v p := by
    subst hmv
    simp only [syncStepFast, syncStep, mkCodeCtx, filterLab_eq, fexpandLN_eq si sj h, hf_orO, hf_orZ]
  unfold syncPairFast syncPair
  dsimp only [mkFlatCtx]
  rw [hfr11, hi0, hi1, hi2, hi3, hi4, hi5, hi6]
  rw [hstep 0 m0 _ rfl, hstep 1 m1 _ rfl, hstep 2 m2 _ rfl, hstep 3 m3 _ rfl,
      hstep 4 m4 _ rfl, hstep 5 m5 _ rfl, hstep 6 m6 _ rfl,
      filterLab_eq, filterLab_eq, hf_andO, hf_andZ]
  rfl

def checkPackedWireFast (fc : FlatCtx) (m0 m1 m2 m3 m4 m5 m6 w : ℕ) : Bool :=
  let si := w &&& 15
  let sj := (w >>> 4) &&& 15
  if si < sj && sj < 11 then
    match syncPairFast fc m0 m1 m2 m3 m4 m5 m6 si sj with
    | (H, T) =>
      let c0 := (w >>> 8) &&& 1023
      let c1 := (w >>> 18) &&& 1023
      let c2 := (w >>> 28) &&& 1023
      let c3 := (w >>> 38) &&& 1023
      let c4 := (w >>> 48) &&& 1023
      let c5 := (w >>> 58) &&& 1023
      let c6 := (w >>> 68) &&& 1023
      fvalid7 c0 c1 c2 c3 c4 c5 c6 H T
  else false

lemma checkPackedWireFast_eq {g : Fin 22} {fg : FastGraph} (hfg : fastGraphOK g fg = true)
    (code m0 m1 m2 m3 m4 m5 m6 w : ℕ) :
    checkPackedWireFast (mkFlatCtx fg code) m0 m1 m2 m3 m4 m5 m6 w =
      checkPackedWire (mkCodeCtx g code) ![m0, m1, m2, m3, m4, m5, m6] w := by
  unfold checkPackedWireFast checkPackedWire
  by_cases hlt : (w &&& 15) < ((w >>> 4) &&& 15) ∧ ((w >>> 4) &&& 15) < 11
  · have hcond : (decide ((w &&& 15) < ((w >>> 4) &&& 15)) &&
        decide (((w >>> 4) &&& 15) < 11)) = true := by
      simp [hlt.1, hlt.2]
    rw [if_pos hcond, dif_pos hlt]
    rw [syncPairFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 ⟨w &&& 15, by omega⟩ ⟨(w >>> 4) &&& 15, hlt.2⟩ hlt.1]
  · have hcond : (decide ((w &&& 15) < ((w >>> 4) &&& 15)) &&
        decide (((w >>> 4) &&& 15) < 11)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [if_neg (by simp [hcond]), dif_neg hlt]

def checkOrdStepFast (fc : FlatCtx) (m0 m1 m2 m3 m4 m5 m6 : ℕ) (st : OrdStep) : Bool :=
  if h : st.si < st.sj then
    st.u != st.si && st.u != st.sj && st.l != st.si && st.l != st.sj &&
    match syncPairFast fc m0 m1 m2 m3 m4 m5 m6 st.si.val st.sj.val with
    | (H, T) =>
      let ui := syncIdx st.si st.sj h st.u
      let li := syncIdx st.si st.sj h st.l
      verify7 st.P (fopt ui li st.h1 H) (fopt ui li st.t1 T)
  else false

def checkTableCertFast (fc : FlatCtx) (m0 m1 m2 m3 m4 m5 m6 : ℕ) : TableCert → Bool
  | .wire si sj c0 c1 c2 c3 c4 c5 c6 =>
    if si < sj then
      match syncPairFast fc m0 m1 m2 m3 m4 m5 m6 si.val sj.val with
      | (H, T) => fvalid7 c0 c1 c2 c3 c4 c5 c6 H T
    else false
  | .proof si sj P =>
    if si < sj then
      match syncPairFast fc m0 m1 m2 m3 m4 m5 m6 si.val sj.val with
      | (H, T) => verify7 P H T
    else false
  | .cycle steps =>
    match steps with
    | [] => false
    | st0 :: rest =>
      checkOrdStepFast fc m0 m1 m2 m3 m4 m5 m6 st0 &&
      go st0.u st0.l rest
  | .analytic _ => false
where
  go (startU prevL : Fin 11) : List OrdStep → Bool
    | [] => prevL == startU
    | st :: tl =>
      st.u == prevL && checkOrdStepFast fc m0 m1 m2 m3 m4 m5 m6 st && go startU st.l tl

private lemma checkOrdStepFast_eq {g : Fin 22} {fg : FastGraph} (hfg : fastGraphOK g fg = true)
    (code m0 m1 m2 m3 m4 m5 m6 : ℕ) (st : OrdStep) :
    checkOrdStepFast (mkFlatCtx fg code) m0 m1 m2 m3 m4 m5 m6 st =
      checkOrdStep (mkCodeCtx g code) ![m0, m1, m2, m3, m4, m5, m6] st := by
  unfold checkOrdStepFast checkOrdStep
  by_cases hlt : st.si < st.sj
  · rw [dif_pos hlt, dif_pos hlt,
      syncPairFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 st.si st.sj hlt]
  · rw [dif_neg hlt, dif_neg hlt]

lemma checkTableCertFast_eq {g : Fin 22} {fg : FastGraph} (hfg : fastGraphOK g fg = true)
    (code m0 m1 m2 m3 m4 m5 m6 : ℕ) (c : TableCert) :
    checkTableCertFast (mkFlatCtx fg code) m0 m1 m2 m3 m4 m5 m6 c =
      checkTableCert (mkCodeCtx g code) ![m0, m1, m2, m3, m4, m5, m6] c := by
  cases c with
  | wire si sj c0 c1 c2 c3 c4 c5 c6 =>
    unfold checkTableCertFast checkTableCert; dsimp only
    by_cases hlt : si < sj
    · rw [if_pos hlt, dif_pos hlt,
        syncPairFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 si sj hlt]
    · rw [if_neg hlt, dif_neg hlt]
  | proof si sj P =>
    unfold checkTableCertFast checkTableCert; dsimp only
    by_cases hlt : si < sj
    · rw [if_pos hlt, dif_pos hlt,
        syncPairFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 si sj hlt]
    · rw [if_neg hlt, dif_neg hlt]
  | cycle steps =>
    cases steps with
    | nil => rfl
    | cons st0 rest =>
      simp only [checkTableCertFast, checkTableCert, checkCycleSteps,
        checkOrdStepFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 st0]
      congr 1
      have hgo : ∀ prevL l,
          checkTableCertFast.go (mkFlatCtx fg code) m0 m1 m2 m3 m4 m5 m6 st0.u prevL l =
            checkCycleSteps.go (mkCodeCtx g code) ![m0, m1, m2, m3, m4, m5, m6] st0 prevL l := by
        intro prevL l
        induction l generalizing prevL with
        | nil => rfl
        | cons st tl ih =>
          simp only [checkTableCertFast.go, checkCycleSteps.go,
            checkOrdStepFast_eq hfg code m0 m1 m2 m3 m4 m5 m6 st, ih]
      exact hgo st0.l rest
  | analytic _ => rfl

def checkOneMFast (g : Fin 22) (code : ℕ) (fc : FlatCtx) (m0 m1 m2 m3 m4 m5 m6 : ℕ)
    (st : List ℕ × List TableCert) : Option (List ℕ × List TableCert) :=
  match st.1 with
  | [] => none
  | w :: ws' =>
    if w != 0 then
      if checkPackedWireFast fc m0 m1 m2 m3 m4 m5 m6 w then some (ws', st.2) else none
    else
      match st.2 with
      | [] => none
      | c :: ex' =>
        match c with
        | .analytic id =>
          if isAnalytic g code ![m0, m1, m2, m3, m4, m5, m6] id then some (ws', ex') else none
        | _ =>
          if checkTableCertFast fc m0 m1 m2 m3 m4 m5 m6 c then some (ws', ex') else none

def checkEntryFast (g : Fin 22) (fg : FastGraph) (ent : CodeCertEntry) : Bool :=
  match mkFlatCtx fg ent.code with
  | fc =>
    let b0 := fastBook fc.fr0.length (!fc.f10.isEmpty) (!fc.f20.isEmpty)
    let b1 := fastBook fc.fr1.length (!fc.f11.isEmpty) (!fc.f21.isEmpty)
    let b2 := fastBook fc.fr2.length (!fc.f12.isEmpty) (!fc.f22.isEmpty)
    let b3 := fastBook fc.fr3.length (!fc.f13.isEmpty) (!fc.f23.isEmpty)
    let b4 := fastBook fc.fr4.length (!fc.f14.isEmpty) (!fc.f24.isEmpty)
    let b5 := fastBook fc.fr5.length (!fc.f15.isEmpty) (!fc.f25.isEmpty)
    let b6 := fastBook fc.fr6.length (!fc.f16.isEmpty) (!fc.f26.isEmpty)
    let res :=
      stepList b0 (fun m0 =>
      stepList b1 (fun m1 =>
      stepList b2 (fun m2 =>
      stepList b3 (fun m3 =>
      stepList b4 (fun m4 =>
      stepList b5 (fun m5 =>
      stepList b6 (fun m6 =>
        checkOneMFast g ent.code fc m0 m1 m2 m3 m4 m5 m6))))))) (ent.wires, ent.extras)
    res.isSome

lemma checkEntryFast_eq {g : Fin 22} {fg : FastGraph} (hfg : fastGraphOK g fg = true)
    (ent : CodeCertEntry) : checkEntryFast g fg ent = checkEntry g ent := by
  have hfg' := hfg
  simp only [fastGraphOK, Bool.and_eq_true, beq_iff_eq] at hfg'
  obtain ⟨⟨⟨⟨⟨⟨⟨hi0, hi1⟩, hi2⟩, hi3⟩, hi4⟩, hi5⟩, hi6⟩, _⟩ := hfg'
  have hbook (v : Fin 7) :
      fastBook (filterLab (unpackLabs ent.code) 0 ((incEdges g v).map Fin.val)).length
        (!(filterLab (unpackLabs ent.code) 1 ((incEdges g v).map Fin.val)).isEmpty)
        (!(filterLab (unpackLabs ent.code) 2 ((incEdges g v).map Fin.val)).isEmpty) =
      bookAt (mkCodeCtx g ent.code) v := by
    simp only [bookAt, mkCodeCtx, filterLab_eq, List.length_map, List.isEmpty_map]
  have hone (m0 m1 m2 m3 m4 m5 m6 : ℕ) (st : List ℕ × List TableCert) :
      checkOneMFast g ent.code (mkFlatCtx fg ent.code) m0 m1 m2 m3 m4 m5 m6 st =
        checkOneM g ent.code (mkCodeCtx g ent.code) ![m0, m1, m2, m3, m4, m5, m6] st := by
    unfold checkOneMFast checkOneM
    cases st.1 with
    | nil => rfl
    | cons w ws' =>
      dsimp only
      by_cases hw : (w != 0) = true
      · rw [if_pos hw, if_pos hw, checkPackedWireFast_eq hfg]
      · rw [if_neg hw, if_neg hw]
        cases st.2 with
        | nil => rfl
        | cons c ex' =>
          cases c <;> simp only [checkTableCertFast_eq hfg]
  have hb0 : fastBook (mkFlatCtx fg ent.code).fr0.length (!(mkFlatCtx fg ent.code).f10.isEmpty)
      (!(mkFlatCtx fg ent.code).f20.isEmpty) = bookAt (mkCodeCtx g ent.code) 0 := by
    dsimp only [mkFlatCtx]; rw [hi0]; exact hbook 0
  have hb1 : fastBook (mkFlatCtx fg ent.code).fr1.length (!(mkFlatCtx fg ent.code).f11.isEmpty)
      (!(mkFlatCtx fg ent.code).f21.isEmpty) = bookAt (mkCodeCtx g ent.code) 1 := by
    dsimp only [mkFlatCtx]; rw [hi1]; exact hbook 1
  have hb2 : fastBook (mkFlatCtx fg ent.code).fr2.length (!(mkFlatCtx fg ent.code).f12.isEmpty)
      (!(mkFlatCtx fg ent.code).f22.isEmpty) = bookAt (mkCodeCtx g ent.code) 2 := by
    dsimp only [mkFlatCtx]; rw [hi2]; exact hbook 2
  have hb3 : fastBook (mkFlatCtx fg ent.code).fr3.length (!(mkFlatCtx fg ent.code).f13.isEmpty)
      (!(mkFlatCtx fg ent.code).f23.isEmpty) = bookAt (mkCodeCtx g ent.code) 3 := by
    dsimp only [mkFlatCtx]; rw [hi3]; exact hbook 3
  have hb4 : fastBook (mkFlatCtx fg ent.code).fr4.length (!(mkFlatCtx fg ent.code).f14.isEmpty)
      (!(mkFlatCtx fg ent.code).f24.isEmpty) = bookAt (mkCodeCtx g ent.code) 4 := by
    dsimp only [mkFlatCtx]; rw [hi4]; exact hbook 4
  have hb5 : fastBook (mkFlatCtx fg ent.code).fr5.length (!(mkFlatCtx fg ent.code).f15.isEmpty)
      (!(mkFlatCtx fg ent.code).f25.isEmpty) = bookAt (mkCodeCtx g ent.code) 5 := by
    dsimp only [mkFlatCtx]; rw [hi5]; exact hbook 5
  have hb6 : fastBook (mkFlatCtx fg ent.code).fr6.length (!(mkFlatCtx fg ent.code).f16.isEmpty)
      (!(mkFlatCtx fg ent.code).f26.isEmpty) = bookAt (mkCodeCtx g ent.code) 6 := by
    dsimp only [mkFlatCtx]; rw [hi6]; exact hbook 6
  unfold checkEntryFast checkEntry
  dsimp only
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  have hstep_congr : ∀ (l : List ℕ) (f1 f2 : ℕ → List ℕ × List TableCert → Option (List ℕ × List TableCert))
      (st : List ℕ × List TableCert), (∀ x s, f1 x s = f2 x s) → stepList l f1 st = stepList l f2 st := by
    intro l f1 f2 st hf
    induction l generalizing st with
    | nil => rfl
    | cons a tl ih =>
      simp only [stepList, hf a st]
      cases f2 a st with
      | none => rfl
      | some s' => exact ih s'
  apply congrArg Option.isSome
  apply hstep_congr; intro m0 s0
  apply hstep_congr; intro m1 s1
  apply hstep_congr; intro m2 s2
  apply hstep_congr; intro m3 s3
  apply hstep_congr; intro m4 s4
  apply hstep_congr; intro m5 s5
  apply hstep_congr; intro m6 s6
  exact hone m0 m1 m2 m3 m4 m5 m6 s6

lemma all_append_ok {α : Type} {f : α → Bool} {l1 l2 : List α}
    (h1 : l1.all f = true) (h2 : l2.all f = true) : (l1 ++ l2).all f = true := by
  simp [List.all_append, h1, h2]

lemma checkCodeDFS_step {fg : FastGraph} {leaf : ℕ → Bool} {rem labs : ℕ}
    (h : 10 - rem < 11)
    (h0 : (!stepPruneOK fg ⟨10 - rem, h⟩ labs || checkCodeDFS fg leaf rem labs) = true)
    (h1 : (!stepPruneOK fg ⟨10 - rem, h⟩ (labs ||| (1 <<< (2 * (10 - rem)))) ||
           checkCodeDFS fg leaf rem (labs ||| (1 <<< (2 * (10 - rem))))) = true)
    (h2 : (!stepPruneOK fg ⟨10 - rem, h⟩ (labs ||| (2 <<< (2 * (10 - rem)))) ||
           checkCodeDFS fg leaf rem (labs ||| (2 <<< (2 * (10 - rem))))) = true) :
    checkCodeDFS fg leaf (rem + 1) labs = true := by
  simp only [checkCodeDFS, dif_pos h, h0, h1, h2, Bool.and_self]

lemma checkCodeDFS_or_ok {fg : FastGraph} {leaf : ℕ → Bool} {e : Fin 11} {rem labs : ℕ}
    (hc : checkCodeDFS fg leaf rem labs = true) :
    (!stepPruneOK fg e labs || checkCodeDFS fg leaf rem labs) = true := by
  simp [hc]

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenFreeBook
