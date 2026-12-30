import ElevenCore
import ElevenGraphData

/-! Complete classification of all 11-edge no-leaf seven-player graphs satisfying
the surviving structural invariants (`short = ∅`, `SeparatedTips`, `ClosedTips`,
`WideCuts`, `tips ≤ 3`, every tip adjacent to a vertex of degree ≥ 4) into the
exact 22 canonical isomorphism classes `G0..G21`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenGraph
open BinaryReduction BinaryReduction.Rigidity Wire Channel

/-! ## 1. Pair indexing & pure-Nat graph predicates -/

def bit (m k : ℕ) : ℕ := (m >>> k) &&& 1

def pairIdx (a b : ℕ) : ℕ :=
  match a with
  | 0 => b - 1
  | 1 => 4 + b
  | 2 => 8 + b
  | 3 => 11 + b
  | 4 => 13 + b
  | 5 => 14 + b
  | _ => 20

def symPairIdx (a b : ℕ) : ℕ :=
  if a < b then pairIdx a b else pairIdx b a

def hasEdge (m a b : ℕ) : Bool :=
  a != b && m.testBit (symPairIdx a b)

def degAt (m : ℕ) : ℕ → ℕ
  | 0 => bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5
  | 1 => bit m 0 + bit m 6 + bit m 7 + bit m 8 + bit m 9 + bit m 10
  | 2 => bit m 1 + bit m 6 + bit m 11 + bit m 12 + bit m 13 + bit m 14
  | 3 => bit m 2 + bit m 7 + bit m 11 + bit m 15 + bit m 16 + bit m 17
  | 4 => bit m 3 + bit m 8 + bit m 12 + bit m 15 + bit m 18 + bit m 19
  | 5 => bit m 4 + bit m 9 + bit m 13 + bit m 16 + bit m 18 + bit m 20
  | _ => bit m 5 + bit m 10 + bit m 14 + bit m 17 + bit m 19 + bit m 20

def pop10 (x : ℕ) : ℕ :=
  bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 +
  bit x 5 + bit x 6 + bit x 7 + bit x 8 + bit x 9

def pop7 (x : ℕ) : ℕ :=
  bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4 + bit x 5 + bit x 6

def pop21 (m : ℕ) : ℕ :=
  pop10 m + pop10 (m >>> 10) + bit m 20

def adjMask (m : ℕ) : ℕ → ℕ
  | 0 => (bit m 0 <<< 1) + (bit m 1 <<< 2) + (bit m 2 <<< 3) + (bit m 3 <<< 4) + (bit m 4 <<< 5) + (bit m 5 <<< 6)
  | 1 => bit m 0 + (bit m 6 <<< 2) + (bit m 7 <<< 3) + (bit m 8 <<< 4) + (bit m 9 <<< 5) + (bit m 10 <<< 6)
  | 2 => bit m 1 + (bit m 6 <<< 1) + (bit m 11 <<< 3) + (bit m 12 <<< 4) + (bit m 13 <<< 5) + (bit m 14 <<< 6)
  | 3 => bit m 2 + (bit m 7 <<< 1) + (bit m 11 <<< 2) + (bit m 15 <<< 4) + (bit m 16 <<< 5) + (bit m 17 <<< 6)
  | 4 => bit m 3 + (bit m 8 <<< 1) + (bit m 12 <<< 2) + (bit m 15 <<< 3) + (bit m 18 <<< 5) + (bit m 19 <<< 6)
  | 5 => bit m 4 + (bit m 9 <<< 1) + (bit m 13 <<< 2) + (bit m 16 <<< 3) + (bit m 18 <<< 4) + (bit m 20 <<< 6)
  | _ => bit m 5 + (bit m 10 <<< 1) + (bit m 14 <<< 2) + (bit m 17 <<< 3) + (bit m 19 <<< 4) + (bit m 20 <<< 5)

def all7 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

def isGood11 (m : ℕ) : Bool :=
  pop21 m == 11 &&
  all7 (fun i => 2 ≤ degAt m i) &&
  ((if degAt m 0 == 2 then 1 else 0) + (if degAt m 1 == 2 then 1 else 0) +
   (if degAt m 2 == 2 then 1 else 0) + (if degAt m 3 == 2 then 1 else 0) +
   (if degAt m 4 == 2 then 1 else 0) + (if degAt m 5 == 2 then 1 else 0) +
   (if degAt m 6 == 2 then 1 else 0)) ≤ 3 &&
  all7 (fun i =>
    if degAt m i == 2 then
      all7 (fun j =>
        if hasEdge m i j then
          degAt m j != 2 &&
          all7 (fun k =>
            if j < k && hasEdge m i k then
              hasEdge m j k && (4 ≤ degAt m j || 4 ≤ degAt m k)
            else true)
        else true)
    else true) &&
  all7 (fun i =>
    all7 (fun j =>
      if i < j && !hasEdge m i j then
        3 ≤ pop7 (adjMask m i ||| adjMask m j)
      else true))

/-! ## 2. 5-base expansion & binary-tree `rfl` certificate verification -/

def baseA1 : ℕ := (1 <<< 14) + (1 <<< 17) + (1 <<< 19) + (1 <<< 20) + (1 <<< 0) + (1 <<< 1) + (1 <<< 2)
def baseA2 : ℕ := (1 <<< 14) + (1 <<< 17) + (1 <<< 19) + (1 <<< 20) + (1 <<< 1) + (1 <<< 2) + (1 <<< 3)
def baseB2 : ℕ := (1 <<< 4) + (1 <<< 5) + (1 <<< 20) + (1 <<< 17) + (1 <<< 19)
def baseB3 : ℕ := (1 <<< 4) + (1 <<< 5) + (1 <<< 20) + (1 <<< 14) + (1 <<< 17) + (1 <<< 19)
def baseB4 : ℕ := (1 <<< 4) + (1 <<< 5) + (1 <<< 20) + (1 <<< 10) + (1 <<< 14) + (1 <<< 17) + (1 <<< 19)

def expand10 (bm x : ℕ) : ℕ :=
  bm |||
  (bit x 0 <<< 6) ||| (bit x 1 <<< 7) ||| (bit x 2 <<< 8) ||| (bit x 3 <<< 9) |||
  (bit x 4 <<< 11) ||| (bit x 5 <<< 12) ||| (bit x 6 <<< 13) |||
  (bit x 7 <<< 15) ||| (bit x 8 <<< 16) ||| (bit x 9 <<< 18)

def decodePerm (pcode i : ℕ) : ℕ := (pcode >>> (3 * i)) &&& 7

def permValid (pcode : ℕ) : Bool :=
  all7 (fun i => decodePerm pcode i < 7) &&
  all7 (fun i => all7 (fun j => i == j || decodePerm pcode i != decodePerm pcode j))

def permMatches (cm m pcode : ℕ) : Bool :=
  all7 (fun i => all7 (fun j =>
    if i < j then
      cm.testBit (pairIdx i j) == m.testBit (symPairIdx (decodePerm pcode i) (decodePerm pcode j))
    else true))

def certOK (m entry : ℕ) : Bool :=
  let gid := entry >>> 21
  let pcode := entry &&& ((1 <<< 21) - 1)
  if h : gid < 22 then
    permValid pcode && permMatches (canonMask ⟨gid, h⟩) m pcode
  else false

def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow2 d base f && allPow2 d (base + (1 <<< d)) f

lemma allPow2_sound : ∀ (d base : ℕ) (f : ℕ → Bool),
    allPow2 d base f = true → ∀ k, base ≤ k → k < base + 2 ^ d → f k = true
  | 0, base, f, h, k, h1, h2 => by
    have : k = base := by omega
    subst this; exact h
  | d + 1, base, f, h, k, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hsh : (1 : ℕ) <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
    rw [Nat.pow_succ] at h2
    by_cases hlt : k < base + 2 ^ d
    · exact allPow2_sound d base f h.1 k h1 hlt
    · have h2' := allPow2_sound d (base + (1 <<< d)) f h.2 k (by omega) (by omega)
      exact h2'

def checkBase (bm rem : ℕ) (cert : ℕ → ℕ) : Bool :=
  allPow2 10 0 fun x =>
    if pop10 x == rem then
      let m := expand10 bm x
      if isGood11 m then certOK m (cert x) else true
    else true

set_option maxHeartbeats 800000 in
theorem ok_A1 : checkBase baseA1 4 certA1 = true := by decide
set_option maxHeartbeats 800000 in
theorem ok_A2 : checkBase baseA2 4 certA2 = true := by decide
set_option maxHeartbeats 800000 in
theorem ok_B2 : checkBase baseB2 6 certB2 = true := by decide
set_option maxHeartbeats 800000 in
theorem ok_B3 : checkBase baseB3 5 certB3 = true := by decide
set_option maxHeartbeats 800000 in
theorem ok_B4 : checkBase baseB4 4 certB4 = true := by decide

/-! ## 3. Bitwise bridge lemmas -/

private lemma bit_eq_if (m k : ℕ) : bit m k = if m.testBit k then 1 else 0 := by
  unfold bit
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

private lemma testBit_bit_shl (m k s j : ℕ) :
    (bit m k <<< s).testBit j = (decide (j = s) && m.testBit k) := by
  rw [bit_eq_if]
  cases hm : m.testBit k
  · simp
  · rw [if_pos rfl, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : j = s
    · subst h; simp
    · simp [h, Ne.symm h]

private lemma pop10_eq_sum (x : ℕ) :
    pop10 x = ∑ k : Fin 10, if x.testBit k.val then 1 else 0 := by
  unfold pop10
  simp only [bit_eq_if, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.add_zero]
  ac_rfl

private lemma pop7_eq_sum (x : ℕ) :
    pop7 x = ∑ k : Fin 7, if x.testBit k.val then 1 else 0 := by
  unfold pop7
  simp only [bit_eq_if, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.add_zero]
  ac_rfl

private lemma pop21_eq_sum (m : ℕ) :
    pop21 m = ∑ k : Fin 21, if m.testBit k.val then 1 else 0 := by
  unfold pop21 pop10
  simp only [bit_eq_if, Nat.testBit_shiftRight, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]

private lemma adjMask_testBit (m : ℕ) (i j : Fin 7) :
    (adjMask m i.val).testBit j.val = hasEdge m i.val j.val := by
  have aux : ∀ (a0 a1 a2 a3 a4 a5 a6 : Bool) (j : Fin 7),
      ((if a0 then 1 else 0) + ((if a1 then 1 else 0) <<< 1) + ((if a2 then 1 else 0) <<< 2) +
       ((if a3 then 1 else 0) <<< 3) + ((if a4 then 1 else 0) <<< 4) +
       ((if a5 then 1 else 0) <<< 5) + ((if a6 then 1 else 0) <<< 6)).testBit j.val =
      (![a0, a1, a2, a3, a4, a5, a6] j) := by
    decide
  fin_cases i
  · have h := aux false (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5) j
    simp only [adjMask, bit_eq_if]
    have hl : (((if m.testBit 0 then 1 else 0) <<< 1) + ((if m.testBit 1 then 1 else 0) <<< 2) +
        ((if m.testBit 2 then 1 else 0) <<< 3) + ((if m.testBit 3 then 1 else 0) <<< 4) +
        ((if m.testBit 4 then 1 else 0) <<< 5) + ((if m.testBit 5 then 1 else 0) <<< 6)).testBit j.val =
        ![false, m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3, m.testBit 4, m.testBit 5] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 0) false (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 9) (m.testBit 10) j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 0 then 1 else 0) + ((if m.testBit 6 then 1 else 0) <<< 2) +
        ((if m.testBit 7 then 1 else 0) <<< 3) + ((if m.testBit 8 then 1 else 0) <<< 4) +
        ((if m.testBit 9 then 1 else 0) <<< 5) + ((if m.testBit 10 then 1 else 0) <<< 6)).testBit j.val =
        ![m.testBit 0, false, m.testBit 6, m.testBit 7, m.testBit 8, m.testBit 9, m.testBit 10] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 1) (m.testBit 6) false (m.testBit 11) (m.testBit 12) (m.testBit 13) (m.testBit 14) j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 1 then 1 else 0) + ((if m.testBit 6 then 1 else 0) <<< 1) +
        ((if m.testBit 11 then 1 else 0) <<< 3) + ((if m.testBit 12 then 1 else 0) <<< 4) +
        ((if m.testBit 13 then 1 else 0) <<< 5) + ((if m.testBit 14 then 1 else 0) <<< 6)).testBit j.val =
        ![m.testBit 1, m.testBit 6, false, m.testBit 11, m.testBit 12, m.testBit 13, m.testBit 14] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 2) (m.testBit 7) (m.testBit 11) false (m.testBit 15) (m.testBit 16) (m.testBit 17) j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 2 then 1 else 0) + ((if m.testBit 7 then 1 else 0) <<< 1) +
        ((if m.testBit 11 then 1 else 0) <<< 2) + ((if m.testBit 15 then 1 else 0) <<< 4) +
        ((if m.testBit 16 then 1 else 0) <<< 5) + ((if m.testBit 17 then 1 else 0) <<< 6)).testBit j.val =
        ![m.testBit 2, m.testBit 7, m.testBit 11, false, m.testBit 15, m.testBit 16, m.testBit 17] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 3) (m.testBit 8) (m.testBit 12) (m.testBit 15) false (m.testBit 18) (m.testBit 19) j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 3 then 1 else 0) + ((if m.testBit 8 then 1 else 0) <<< 1) +
        ((if m.testBit 12 then 1 else 0) <<< 2) + ((if m.testBit 15 then 1 else 0) <<< 3) +
        ((if m.testBit 18 then 1 else 0) <<< 5) + ((if m.testBit 19 then 1 else 0) <<< 6)).testBit j.val =
        ![m.testBit 3, m.testBit 8, m.testBit 12, m.testBit 15, false, m.testBit 18, m.testBit 19] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 4) (m.testBit 9) (m.testBit 13) (m.testBit 16) (m.testBit 18) false (m.testBit 20) j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 4 then 1 else 0) + ((if m.testBit 9 then 1 else 0) <<< 1) +
        ((if m.testBit 13 then 1 else 0) <<< 2) + ((if m.testBit 16 then 1 else 0) <<< 3) +
        ((if m.testBit 18 then 1 else 0) <<< 4) + ((if m.testBit 20 then 1 else 0) <<< 6)).testBit j.val =
        ![m.testBit 4, m.testBit 9, m.testBit 13, m.testBit 16, m.testBit 18, false, m.testBit 20] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl
  · have h := aux (m.testBit 5) (m.testBit 10) (m.testBit 14) (m.testBit 17) (m.testBit 19) (m.testBit 20) false j
    simp only [adjMask, bit_eq_if]
    have hl : ((if m.testBit 5 then 1 else 0) + ((if m.testBit 10 then 1 else 0) <<< 1) +
        ((if m.testBit 14 then 1 else 0) <<< 2) + ((if m.testBit 17 then 1 else 0) <<< 3) +
        ((if m.testBit 19 then 1 else 0) <<< 4) + ((if m.testBit 20 then 1 else 0) <<< 5)).testBit j.val =
        ![m.testBit 5, m.testBit 10, m.testBit 14, m.testBit 17, m.testBit 19, m.testBit 20, false] j := by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using h
    rw [hl]; fin_cases j <;> rfl

private lemma degAt_eq_sum (m : ℕ) (i : Fin 7) :
    degAt m i.val = ∑ j : Fin 7, if hasEdge m i.val j.val then 1 else 0 := by
  rw [show (∑ j : Fin 7, if hasEdge m i.val j.val then 1 else 0) =
      pop7 (adjMask m i.val) by
    rw [pop7_eq_sum]; exact Finset.sum_congr rfl fun j _ => by rw [adjMask_testBit]]
  have aux : ∀ (a0 a1 a2 a3 a4 a5 a6 : Bool),
      (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
      (if a3 then 1 else 0) + (if a4 then 1 else 0) + (if a5 then 1 else 0) +
      (if a6 then 1 else 0) =
      pop7 ((if a0 then 1 else 0) + ((if a1 then 1 else 0) <<< 1) + ((if a2 then 1 else 0) <<< 2) +
       ((if a3 then 1 else 0) <<< 3) + ((if a4 then 1 else 0) <<< 4) +
       ((if a5 then 1 else 0) <<< 5) + ((if a6 then 1 else 0) <<< 6)) := by
    decide
  fin_cases i
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using
      aux false (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 0) false (m.testBit 6) (m.testBit 7) (m.testBit 8) (m.testBit 9) (m.testBit 10)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 1) (m.testBit 6) false (m.testBit 11) (m.testBit 12) (m.testBit 13) (m.testBit 14)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 2) (m.testBit 7) (m.testBit 11) false (m.testBit 15) (m.testBit 16) (m.testBit 17)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 3) (m.testBit 8) (m.testBit 12) (m.testBit 15) false (m.testBit 18) (m.testBit 19)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 4) (m.testBit 9) (m.testBit 13) (m.testBit 16) (m.testBit 18) false (m.testBit 20)
  · simpa only [degAt, adjMask, bit_eq_if, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.add_zero] using
      aux (m.testBit 5) (m.testBit 10) (m.testBit 14) (m.testBit 17) (m.testBit 19) (m.testBit 20) false

private lemma all7_iff (f : ℕ → Bool) :
    all7 f = true ↔ ∀ i : Fin 7, f i.val = true := by
  unfold all7
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

private def extract10 (m : ℕ) : ℕ :=
  bit m 6 ||| (bit m 7 <<< 1) ||| (bit m 8 <<< 2) ||| (bit m 9 <<< 3) |||
  (bit m 11 <<< 4) ||| (bit m 12 <<< 5) ||| (bit m 13 <<< 6) |||
  (bit m 15 <<< 7) ||| (bit m 16 <<< 8) ||| (bit m 18 <<< 9)

private lemma testBit_extract10 (m : ℕ) (j : ℕ) :
    (extract10 m).testBit j =
    match j with
    | 0 => m.testBit 6 | 1 => m.testBit 7 | 2 => m.testBit 8 | 3 => m.testBit 9
    | 4 => m.testBit 11 | 5 => m.testBit 12 | 6 => m.testBit 13
    | 7 => m.testBit 15 | 8 => m.testBit 16 | 9 => m.testBit 18
    | _ => false := by
  unfold extract10
  simp only [Nat.testBit_or, testBit_bit_shl]
  have hb0 : (bit m 6).testBit j = (decide (j = 0) && m.testBit 6) := by
    simpa using testBit_bit_shl m 6 0 j
  rw [hb0]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp
  | n + 10 => simp [show n + 10 ≠ 1 by omega, show n + 10 ≠ 2 by omega,
      show n + 10 ≠ 3 by omega, show n + 10 ≠ 4 by omega, show n + 10 ≠ 5 by omega,
      show n + 10 ≠ 6 by omega, show n + 10 ≠ 7 by omega, show n + 10 ≠ 8 by omega,
      show n + 10 ≠ 9 by omega]

private lemma extract10_lt (m : ℕ) : extract10 m < 1024 := by
  have hlt : ∀ a : ℕ, (∀ k ≥ 10, a.testBit k = false) → a < 2 ^ 10 := by
    intro a ha
    by_contra! hge
    have hpos : a ≠ 0 := by omega
    have htop := Nat.testBit_log2 hpos
    have hlog : 10 ≤ Nat.log2 a := by
      by_contra! hlt'
      have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) a
      rw [← Nat.log2_eq_log_two] at h1
      have h2 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [ha _ hlog] at htop
    exact absurd htop (by decide)
  exact hlt (extract10 m) fun k hk => by
    rw [testBit_extract10]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
    | _ + 10 => rfl

private lemma expand10_eq_of_outer {bm m : ℕ} (hm : m < 2 ^ 21) (hbm : bm < 2 ^ 21)
    (hbm_in : bm.testBit 6 = false ∧ bm.testBit 7 = false ∧ bm.testBit 8 = false ∧
      bm.testBit 9 = false ∧ bm.testBit 11 = false ∧ bm.testBit 12 = false ∧
      bm.testBit 13 = false ∧ bm.testBit 15 = false ∧ bm.testBit 16 = false ∧ bm.testBit 18 = false)
    (hout : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 10, 14, 17, 19, 20] : List ℕ), m.testBit k = bm.testBit k) :
    expand10 bm (extract10 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold expand10
  simp only [Nat.testBit_or, testBit_bit_shl, testBit_extract10]
  match k with
  | 0 => simp [hout 0 (by decide)]
  | 1 => simp [hout 1 (by decide)]
  | 2 => simp [hout 2 (by decide)]
  | 3 => simp [hout 3 (by decide)]
  | 4 => simp [hout 4 (by decide)]
  | 5 => simp [hout 5 (by decide)]
  | 6 => simp [hbm_in.1]
  | 7 => simp [hbm_in.2.1]
  | 8 => simp [hbm_in.2.2.1]
  | 9 => simp [hbm_in.2.2.2.1]
  | 10 => simp [hout 10 (by decide)]
  | 11 => simp [hbm_in.2.2.2.2.1]
  | 12 => simp [hbm_in.2.2.2.2.2.1]
  | 13 => simp [hbm_in.2.2.2.2.2.2.1]
  | 14 => simp [hout 14 (by decide)]
  | 15 => simp [hbm_in.2.2.2.2.2.2.2.1]
  | 16 => simp [hbm_in.2.2.2.2.2.2.2.2.1]
  | 17 => simp [hout 17 (by decide)]
  | 18 => simp [hbm_in.2.2.2.2.2.2.2.2.2]
  | 19 => simp [hout 19 (by decide)]
  | 20 => simp [hout 20 (by decide)]
  | n + 21 =>
    have h1 : bm.testBit (n + 21) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hbm (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : m.testBit (n + 21) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h1, h2, show n + 21 ≠ 6 by omega, show n + 21 ≠ 7 by omega, show n + 21 ≠ 8 by omega,
      show n + 21 ≠ 9 by omega, show n + 21 ≠ 11 by omega, show n + 21 ≠ 12 by omega,
      show n + 21 ≠ 13 by omega, show n + 21 ≠ 15 by omega, show n + 21 ≠ 16 by omega,
      show n + 21 ≠ 18 by omega]

private lemma pop10_extract10_eq {bm m rem : ℕ} (hpop : pop21 m = 11)
    (hbm_pop : pop21 bm = 11 - rem) (hrem : rem ≤ 11)
    (hbm_in : bm.testBit 6 = false ∧ bm.testBit 7 = false ∧ bm.testBit 8 = false ∧
      bm.testBit 9 = false ∧ bm.testBit 11 = false ∧ bm.testBit 12 = false ∧
      bm.testBit 13 = false ∧ bm.testBit 15 = false ∧ bm.testBit 16 = false ∧ bm.testBit 18 = false)
    (hout : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 10, 14, 17, 19, 20] : List ℕ), m.testBit k = bm.testBit k) :
    pop10 (extract10 m) = rem := by
  unfold pop21 pop10 at hpop hbm_pop
  unfold pop10
  simp only [bit_eq_if, Nat.testBit_shiftRight, Nat.reduceAdd, Nat.add_zero, testBit_extract10] at hpop hbm_pop ⊢
  rw [hout 0 (by decide), hout 1 (by decide), hout 2 (by decide), hout 3 (by decide),
    hout 4 (by decide), hout 5 (by decide), hout 10 (by decide), hout 14 (by decide),
    hout 17 (by decide), hout 19 (by decide), hout 20 (by decide)] at hpop
  rw [hbm_in.1, hbm_in.2.1, hbm_in.2.2.1, hbm_in.2.2.2.1, hbm_in.2.2.2.2.1, hbm_in.2.2.2.2.2.1,
    hbm_in.2.2.2.2.2.2.1, hbm_in.2.2.2.2.2.2.2.1, hbm_in.2.2.2.2.2.2.2.2.1, hbm_in.2.2.2.2.2.2.2.2.2] at hbm_pop
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbm_pop
  omega

/-! ## 4. Bridge between `Conditions p` and `isGood11 (graphMask p u)` -/

noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

structure Conditions (p : Bias) : Prop where
  eleven : (live p).card = 11
  all : short p = ∅
  separated : SeparatedTips p
  closed : ClosedTips p
  wide : WideCuts p
  few : (tips p).card ≤ 3
  attach : ∀ i ∈ tips p, ∃ j ∈ TenGraph.high p, Link p i j

theorem conditions (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (he : (live p).card = 11) (hs : short p = ∅) : Conditions p := by
  obtain ⟨x, hx, h0⟩ := root_exists
  have hv := (seven_lower (exact_max hx h0).1).lt_of_ne
    (fun h => hn (h ▸ exact_max hx h0))
  have hc := ht.core_cases hx h0 hv
  have hcolor := remaining_tip ht hx h0 hv
  have hh := ht.hard_tips hx h0 hv
  refine ⟨he, hs, hc.separated, hc.closed, hc.wide, tips_count ht hc.separated, ?_⟩
  intro i hi
  obtain ⟨j, hj⟩ := neighbor ht i
  obtain ⟨k, hk, hne, htip⟩ := second_neighbor hj (tip_mem.mp hi)
  let r : Triangle := ⟨j, k, i, hne, hk.1.symm, hj.1⟩
  obtain ⟨hf, b, h1, h2⟩ := hcolor r htip hj.2 hk.flip.2
  have hL : Live p t r b := ⟨htip, hj.2, hk.flip.2, hf, h1, h2⟩
  rcases (hh _ _ hL).1 with h | h
  · exact ⟨k, TenGraph.high_mem.mpr h.1, hk⟩
  · exact ⟨j, TenGraph.high_mem.mpr h.1, hj⟩

structure Frame11 (p : Bias) (g : Fin 22) where
  v : Fin 7 → Player
  bij : Function.Bijective v
  link : ∀ i j : Fin 7, i < j → (Link p (v i) (v j) ↔ (canonMask g).testBit (pairIdx i.val j.val) = true)

private def pairEnd1 : Fin 21 → Fin 7 :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]

private def pairEnd2 : Fin 21 → Fin 7 :=
  ![1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]

private lemma pairEnd_lt (k : Fin 21) : pairEnd1 k < pairEnd2 k := by
  fin_cases k <;> decide

private lemma pairIdx_pairEnd (k : Fin 21) : pairIdx (pairEnd1 k).val (pairEnd2 k).val = k.val := by
  fin_cases k <;> decide

private lemma pairEnd_pairIdx (i j : Fin 7) (hij : i < j) :
    ∃ k : Fin 21, pairEnd1 k = i ∧ pairEnd2 k = j ∧ pairIdx i.val j.val = k.val := by
  have h : ∀ a b : Fin 7, a < b →
      ∃ k : Fin 21, pairEnd1 k = a ∧ pairEnd2 k = b ∧ pairIdx a.val b.val = k.val := by decide
  exact h i j hij

private def maskOf (f : Fin 21 → Bool) : ℕ :=
  ∑ k : Fin 21, if f k then 2 ^ k.val else 0

private lemma testBit_add_pow_of_lt {a m j : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit j = if j = m then true else a.testBit j := by
  have hmod : (a + 2 ^ m) / 2 ^ j =
      if j ≤ m then a / 2 ^ j + 2 ^ (m - j) else a / 2 ^ j := by
    by_cases hjm : j ≤ m
    · rw [if_pos hjm]
      have hpow : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hjm]
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
    · rw [if_neg hjm]
      have h1 : a + 2 ^ m < 2 ^ j := by
        have h2 : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at h2; omega
      have h3 : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h3]
  simp only [Nat.testBit_eq_decide_div_mod_eq, hmod]
  by_cases hjm : j = m
  · subst hjm
    have h0 : a / 2 ^ j = 0 := Nat.div_eq_of_lt ha
    simp [h0]
  · rw [if_neg hjm]
    by_cases hle : j ≤ m
    · rw [if_pos hle]
      have heven : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.add_mul_mod_self_left]
    · rw [if_neg hle]

private lemma testBit_maskOf (f : Fin 21 → Bool) (k : Fin 21) :
    (maskOf f).testBit k.val = f k := by
  have aux : ∀ (n : ℕ) (g : ℕ → Bool) (j : ℕ),
      (∑ i ∈ Finset.range n, if g i then 2 ^ i else 0).testBit j =
      (decide (j < n) && g j) := by
    intro n g
    induction n with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [Finset.sum_range_succ]
      have hlt : (∑ i ∈ Finset.range m, if g i then 2 ^ i else 0) < 2 ^ m := by
        have hle : (∑ i ∈ Finset.range m, if g i then 2 ^ i else 0) ≤
            ∑ i ∈ Finset.range m, 2 ^ i := Finset.sum_le_sum fun _ _ => by
              split_ifs
              · exact le_refl _
              · exact Nat.zero_le _
        have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := fun n => by
          induction n with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_two]
            exact Nat.add_lt_add_right ihr (2 ^ r)
        have hgeom_m := hgeom m
        omega
      by_cases hg : g m = true
      · rw [if_pos hg, testBit_add_pow_of_lt hlt]
        by_cases hjm : j = m
        · subst hjm; simp [hg]
        · rw [if_neg hjm, ih j]
          by_cases h1 : j < m
          · simp [h1, show j < m + 1 by omega]
          · simp [h1, show ¬j < m + 1 by omega]
      · simp only [Bool.not_eq_true] at hg
        rw [if_neg (by simp [hg]), Nat.add_zero, ih j]
        by_cases hjm : j = m
        · subst hjm; simp [hg]
        · by_cases h1 : j < m
          · simp [h1, show j < m + 1 by omega]
          · simp [h1, show ¬j < m + 1 by omega]
  let g : ℕ → Bool := fun i => if h : i < 21 then f ⟨i, h⟩ else false
  have hsum : maskOf f = ∑ i ∈ Finset.range 21, if g i then 2 ^ i else 0 := by
    unfold maskOf
    rw [show (∑ k : Fin 21, if f k then 2 ^ k.val else 0) =
        ∑ k : Fin 21, (fun i => if g i then 2 ^ i else 0) k.val from
      Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]]
    exact Fin.sum_univ_eq_sum_range (fun i => if g i then 2 ^ i else 0) 21
  rw [hsum, aux 21 g k.val]
  simp [g, k.isLt]

private lemma maskOf_lt (f : Fin 21 → Bool) : maskOf f < 2 ^ 21 := by
  have h1 : maskOf f ≤ ∑ k : Fin 21, 2 ^ k.val :=
    Finset.sum_le_sum fun _ _ => by
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
  have h2 : (∑ k : Fin 21, 2 ^ k.val) < 2 ^ 21 := by decide
  omega

private def graphMask (p : Bias) (u : Fin 7 → Player) : ℕ := by
  classical
  exact maskOf fun k => decide (Link p (u (pairEnd1 k)) (u (pairEnd2 k)))

private lemma graphMask_lt (p : Bias) (u : Fin 7 → Player) : graphMask p u < 2 ^ 21 := by
  classical
  exact maskOf_lt _

private lemma testBit_graphMask (p : Bias) (u : Fin 7 → Player) (i j : Fin 7) (hij : i < j) :
    (graphMask p u).testBit (pairIdx i.val j.val) = true ↔ Link p (u i) (u j) := by
  classical
  obtain ⟨k, h1, h2, hk⟩ := pairEnd_pairIdx i j hij
  rw [hk, graphMask, testBit_maskOf, h1, h2, decide_eq_true_eq]

private lemma hasEdge_graphMask (p : Bias) (u : Fin 7 → Player) (i j : Fin 7) :
    hasEdge (graphMask p u) i.val j.val = true ↔ Link p (u i) (u j) := by
  unfold hasEdge symPairIdx
  by_cases hij : i = j
  · subst hij
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h => h.1 rfl
  · have hne : (i.val != j.val) = true := bne_iff_ne.mpr (fun h => hij (Fin.ext h))
    rw [hne, Bool.true_and]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_pos (show i.val < j.val from hlt)]
      exact testBit_graphMask p u i j hlt
    · rw [if_neg (show ¬i.val < j.val from not_lt.mpr (le_of_lt hgt))]
      rw [testBit_graphMask p u j i hgt]
      exact ⟨Link.flip, Link.flip⟩

private lemma pop21_graphMask (p : Bias) (u : Fin 7 → Player) (hbij : Function.Bijective u) :
    pop21 (graphMask p u) = (live p).card := by
  classical
  rw [pop21_eq_sum]
  let S : Finset (Fin 21) := Finset.univ.filter fun k => (graphMask p u).testBit k.val
  have hsum : (∑ k : Fin 21, if (graphMask p u).testBit k.val then 1 else 0) = S.card := by
    rw [Finset.card_filter]
  rw [hsum]
  let φ : Fin 21 → Axis := fun k => spoke (u (pairEnd1 k)) (u (pairEnd2 k))
  apply Finset.card_bij (fun k _ => φ k)
  · intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlink : Link p (u (pairEnd1 k)) (u (pairEnd2 k)) := by
      rw [← testBit_graphMask p u _ _ (pairEnd_lt k), pairIdx_pairEnd]
      exact hk
    exact hlink.2
  · intro k1 _ k2 _ heq
    have h1 : (φ k1).val = (φ k2).val := congrArg Subtype.val heq
    have hne1 : u (pairEnd1 k1) ≠ u (pairEnd2 k1) := hbij.1.ne (ne_of_lt (pairEnd_lt k1))
    have hne2 : u (pairEnd1 k2) ≠ u (pairEnd2 k2) := hbij.1.ne (ne_of_lt (pairEnd_lt k2))
    simp only [φ, spoke, dif_pos hne1, dif_pos hne2] at h1
    have hpair : ({pairEnd1 k1, pairEnd2 k1} : Finset (Fin 7)) = {pairEnd1 k2, pairEnd2 k2} := by
      ext x
      have := congrArg (fun s : Finset Player => u x ∈ s) h1
      simpa [hbij.1.eq_iff] using this
    have hlt1 := pairEnd_lt k1
    have hlt2 := pairEnd_lt k2
    have hm1 : pairEnd1 k1 ∈ ({pairEnd1 k2, pairEnd2 k2} : Finset (Fin 7)) := by rw [← hpair]; simp
    have hm2 : pairEnd2 k1 ∈ ({pairEnd1 k2, pairEnd2 k2} : Finset (Fin 7)) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have he1 : pairEnd1 k1 = pairEnd1 k2 := by
      rcases hm1 with h | h <;> rcases hm2 with h' | h'
      · exact h
      · exact h
      · exfalso; rw [h, h'] at hlt1; exact (lt_asymm hlt1 hlt2).elim
      · exfalso; rw [h, h'] at hlt1; exact (lt_irrefl _ hlt1).elim
    have he2 : pairEnd2 k1 = pairEnd2 k2 := by
      rcases hm2 with h' | h'
      · exfalso; rw [he1, h'] at hlt1; exact (lt_irrefl _ hlt1).elim
      · exact h'
    have hidx : pairIdx (pairEnd1 k1).val (pairEnd2 k1).val =
        pairIdx (pairEnd1 k2).val (pairEnd2 k2).val := by rw [he1, he2]
    rw [pairIdx_pairEnd, pairIdx_pairEnd] at hidx
    exact Fin.ext hidx
  · intro d hd
    obtain ⟨x, y, hxy, hval⟩ := Finset.card_eq_two.mp d.property
    obtain ⟨a, rfl⟩ := hbij.2 x
    obtain ⟨b, rfl⟩ := hbij.2 y
    have hab : a ≠ b := fun h => hxy (congrArg u h)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨k, h1, h2, hk⟩ := pairEnd_pairIdx a b hlt
      have hd_eq : φ k = d := Subtype.ext (by simp only [φ, h1, h2, spoke, dif_pos hxy, hval])
      refine ⟨k, ?_, hd_eq⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hk, testBit_graphMask p u a b hlt]
      exact ⟨hxy, by
        have : spoke (u a) (u b) = d := by rw [← h1, ← h2]; exact hd_eq
        rwa [this]⟩
    · obtain ⟨k, h1, h2, hk⟩ := pairEnd_pairIdx b a hgt
      have hd_eq : φ k = d := Subtype.ext (by
        simp only [φ, h1, h2, spoke, dif_pos hxy.symm, hval, Finset.pair_comm])
      refine ⟨k, ?_, hd_eq⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hk, testBit_graphMask p u b a hgt]
      exact ⟨hxy.symm, by
        have : spoke (u b) (u a) = d := by rw [← h1, ← h2]; exact hd_eq
        rwa [this]⟩

private lemma degAt_graphMask (p : Bias) (u : Fin 7 → Player) (hbij : Function.Bijective u) (i : Fin 7) :
    degAt (graphMask p u) i.val = (ports p (u i)).card := by
  classical
  rw [degAt_eq_sum]
  let S : Finset (Fin 7) := Finset.univ.filter fun j => hasEdge (graphMask p u) i.val j.val
  have hsum : (∑ j : Fin 7, if hasEdge (graphMask p u) i.val j.val then 1 else 0) = S.card := by
    rw [Finset.card_filter]
  rw [hsum]
  apply Finset.card_bij (fun j _ => spoke (u i) (u j))
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlink := (hasEdge_graphMask p u i j).mp hj
    exact Finset.mem_filter.mpr ⟨hlink.2, by simp [spoke, hlink.1]⟩
  · intro j1 hj1 j2 hj2 heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    have hl1 := (hasEdge_graphMask p u i j1).mp hj1
    have hl2 := (hasEdge_graphMask p u i j2).mp hj2
    have hv : ({u i, u j1} : Finset Player) = {u i, u j2} := by
      have := congrArg Subtype.val heq
      simpa [spoke, hl1.1, hl2.1] using this
    have hm : u j1 ∈ ({u i, u j2} : Finset Player) := by rw [← hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact (hl1.1 h.symm).elim
    · exact hbij.1 h
  · intro d hd
    obtain ⟨hlive, hmem⟩ := Finset.mem_filter.mp hd
    obtain ⟨x, y, hxy, hval⟩ := Finset.card_eq_two.mp d.property
    have hm : u i ∈ ({x, y} : Finset Player) := hval ▸ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · obtain ⟨j, rfl⟩ := hbij.2 y
      have hd_eq : spoke (u i) (u j) = d := Subtype.ext (by simp [spoke, hxy, hval])
      refine ⟨j, ?_, hd_eq⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hasEdge_graphMask p u i j).mpr ⟨hxy, hd_eq.symm ▸ hlive⟩
    · obtain ⟨j, rfl⟩ := hbij.2 x
      have hd_eq : spoke (u i) (u j) = d := Subtype.ext (by simp [spoke, hxy.symm, hval, Finset.pair_comm])
      refine ⟨j, ?_, hd_eq⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hasEdge_graphMask p u i j).mpr ⟨hxy.symm, hd_eq.symm ▸ hlive⟩

private lemma isGood11_graphMask (h : Conditions p) (u : Fin 7 → Player) (hbij : Function.Bijective u) :
    isGood11 (graphMask p u) = true := by
  classical
  have hdeg := degAt_graphMask p u hbij
  have hmin : ∀ i : Player, 2 ≤ (ports p i).card := by
    intro i; by_contra! hn
    have hu := short_mem.mpr hn
    rw [h.all] at hu
    exact Finset.notMem_empty _ hu
  simp only [isGood11, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, all7_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [pop21_graphMask p u hbij, h.eleven]
  · intro i; rw [hdeg i]; exact hmin (u i)
  · let S : Finset (Fin 7) := Finset.univ.filter fun i => degAt (graphMask p u) i.val = 2
    have hsum : (if degAt (graphMask p u) 0 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 1 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 2 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 3 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 4 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 5 = 2 then 1 else 0) +
        (if degAt (graphMask p u) 6 = 2 then 1 else 0) = S.card := by
      rw [Finset.card_filter]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Nat.add_zero, Nat.reduceAdd, Nat.add_assoc]
    rw [hsum]
    have hcard : S.card = (tips p).card := by
      apply Finset.card_bij (fun i _ => u i)
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hdeg] at hi
        exact tip_mem.mpr hi
      · intro a _ b _ heq; exact hbij.1 heq
      · intro x hx
        obtain ⟨i, rfl⟩ := hbij.2 x
        exact ⟨i, by simp [S, hdeg, tip_mem.mp hx], rfl⟩
    rw [hcard]; exact h.few
  · intro i
    split_ifs with htip_i
    · have htip_card : (ports p (u i)).card = 2 := by simpa [hdeg i] using htip_i
      rw [all7_iff]
      intro j
      split_ifs with hij
      · have hlink_ij : Link p (u i) (u j) := (hasEdge_graphMask p u i j).mp hij
        rw [Bool.and_eq_true, bne_iff_ne, all7_iff]
        refine ⟨by rw [hdeg j]; have := h.separated (u i) (u j) hlink_ij htip_card; omega, ?_⟩
        intro k
        split_ifs with hjk
        · have hjk' : j.val < k.val ∧ hasEdge (graphMask p u) i.val k.val = true := by
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using hjk
          have hlink_ik : Link p (u i) (u k) := (hasEdge_graphMask p u i k).mp hjk'.2
          have hne_jk : u j ≠ u k := hbij.1.ne (fun he => by have := congrArg Fin.val he; omega)
          have hsub : ({spoke (u i) (u j), spoke (u i) (u k)} : Batch) ⊆ ports p (u i) := by
            intro d hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hlink_ij.2, by simp [spoke, hlink_ij.1]⟩
            · exact Finset.mem_filter.mpr ⟨hlink_ik.2, by simp [spoke, hlink_ik.1]⟩
          have hne_sp : spoke (u i) (u j) ≠ spoke (u i) (u k) := by
            intro heq
            have hv := congrArg Subtype.val heq
            simp only [spoke, dif_pos hlink_ij.1, dif_pos hlink_ik.1] at hv
            have hm : u j ∈ ({u i, u k} : Finset Player) := by rw [← hv]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1
            · exact hlink_ij.1 h1.symm
            · exact hne_jk h1
          have heq_ports : ports p (u i) = {spoke (u i) (u j), spoke (u i) (u k)} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_sp, htip_card])).symm
          have hlink_jk : Link p (u j) (u k) := h.closed (u i) (u j) (u k) htip_card hlink_ij hlink_ik hne_jk
          rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hdeg j, hdeg k]
          refine ⟨(hasEdge_graphMask p u j k).mpr hlink_jk, ?_⟩
          obtain ⟨w, hw_high, hlink_iw⟩ := h.attach (u i) (tip_mem.mpr htip_card)
          have hw_mem : spoke (u i) w ∈ ports p (u i) :=
            Finset.mem_filter.mpr ⟨hlink_iw.2, by simp [spoke, hlink_iw.1]⟩
          rw [heq_ports, Finset.mem_insert, Finset.mem_singleton] at hw_mem
          have hw_eq : w = u j ∨ w = u k := by
            rcases hw_mem with he | he
            · have hv := congrArg Subtype.val he
              simp only [spoke, dif_pos hlink_iw.1, dif_pos hlink_ij.1] at hv
              have hm : w ∈ ({u i, u j} : Finset Player) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact .inl (hm.resolve_left hlink_iw.1.symm)
            · have hv := congrArg Subtype.val he
              simp only [spoke, dif_pos hlink_iw.1, dif_pos hlink_ik.1] at hv
              have hm : w ∈ ({u i, u k} : Finset Player) := by rw [← hv]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact .inr (hm.resolve_left hlink_iw.1.symm)
          rcases hw_eq with rfl | rfl
          · exact .inl (TenGraph.high_mem.mp hw_high)
          · exact .inr (TenGraph.high_mem.mp hw_high)
        · rfl
      · rfl
    · rfl
  · intro i j
    split_ifs with hij
    · simp only [Bool.not_eq_true'] at hij
      have hne : u i ≠ u j := hbij.1.ne (fun he => by have := congrArg Fin.val he; omega)
      have hnlink : ¬Link p (u i) (u j) := fun hl => by
        rw [(hasEdge_graphMask p u i j).mpr hl] at hij; exact absurd hij.2 (by decide)
      have hwide : 3 ≤ (fan p (u i) ∪ fan p (u j)).card := h.wide (u i) (u j) hne hnlink
      rw [decide_eq_true_eq, pop7_eq_sum]
      let S : Finset (Fin 7) := Finset.univ.filter fun k =>
        (adjMask (graphMask p u) i.val ||| adjMask (graphMask p u) j.val).testBit k.val
      have hsum : (∑ k : Fin 7, if (adjMask (graphMask p u) i.val ||| adjMask (graphMask p u) j.val).testBit k.val then 1 else 0) = S.card := by
        rw [Finset.card_filter]
      rw [hsum]
      have hcard : S.card = (fan p (u i) ∪ fan p (u j)).card := by
        apply Finset.card_bij (fun k _ => u k)
        · intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or,
            adjMask_testBit, Bool.or_eq_true] at hk
          rw [Finset.mem_union, mem_fan, mem_fan]
          rcases hk with h1 | h2
          · exact .inl ((hasEdge_graphMask p u i k).mp h1)
          · exact .inr ((hasEdge_graphMask p u j k).mp h2)
        · intro a _ b _ heq; exact hbij.1 heq
        · intro x hx
          obtain ⟨k, rfl⟩ := hbij.2 x
          rw [Finset.mem_union, mem_fan, mem_fan] at hx
          refine ⟨k, ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_or,
            adjMask_testBit, Bool.or_eq_true]
          rcases hx with h1 | h2
          · exact .inl ((hasEdge_graphMask p u i k).mpr h1)
          · exact .inr ((hasEdge_graphMask p u j k).mpr h2)
      rw [hcard]; exact hwide
    · rfl

private lemma frame_of_certOK {u : Fin 7 → Player} (hbij : Function.Bijective u)
    {entry : ℕ} (hok : certOK (graphMask p u) entry = true) :
    ∃ g : Fin 22, Nonempty (Frame11 p g) := by
  unfold certOK at hok
  dsimp only at hok
  split_ifs at hok with hgid
  simp only [Bool.and_eq_true, permValid, permMatches, all7_iff] at hok
  obtain ⟨⟨hlt, hinj_b⟩, hmatch⟩ := hok
  set pcode := entry &&& ((1 <<< 21) - 1)
  let π : Fin 7 → Fin 7 := fun i => ⟨decodePerm pcode i.val, of_decide_eq_true (hlt i)⟩
  have hπ_inj : Function.Injective π := by
    intro a b hab
    by_contra hne
    have h1 := hinj_b a b
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    rcases h1 with he | hne'
    · exact hne (Fin.ext he)
    · exact hne' (congrArg Fin.val hab)
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ_inj
  refine ⟨⟨entry >>> 21, hgid⟩, ⟨⟨u ∘ π, hbij.comp hπ_bij, ?_⟩⟩⟩
  intro i j hij
  have hm := hmatch i j
  rw [if_pos (show i.val < j.val from hij), beq_iff_eq] at hm
  have hne_π : π i ≠ π j := hπ_inj.ne (ne_of_lt hij)
  have hne_val : ((π i).val != (π j).val) = true :=
    bne_iff_ne.mpr (fun he => hne_π (Fin.ext he))
  have he : hasEdge (graphMask p u) (π i).val (π j).val = true ↔
      (canonMask ⟨entry >>> 21, hgid⟩).testBit (pairIdx i.val j.val) = true := by
    unfold hasEdge
    rw [hne_val, Bool.true_and]
    change (graphMask p u).testBit (symPairIdx (decodePerm pcode i.val) (decodePerm pcode j.val)) = true ↔ _
    rw [hm]
  simpa [Function.comp_apply, hasEdge_graphMask p u (π i) (π j)] using he

private lemma classify_of_base (h : Conditions p) (u : Fin 7 → Player) (hbij : Function.Bijective u)
    {bm rem : ℕ} {cert : ℕ → ℕ}
    (hcheck : checkBase bm rem cert = true) (hrem : rem ≤ 11)
    (hbm_lt : bm < 2 ^ 21) (hbm_pop : pop21 bm = 11 - rem)
    (hbm_in : bm.testBit 6 = false ∧ bm.testBit 7 = false ∧ bm.testBit 8 = false ∧
      bm.testBit 9 = false ∧ bm.testBit 11 = false ∧ bm.testBit 12 = false ∧
      bm.testBit 13 = false ∧ bm.testBit 15 = false ∧ bm.testBit 16 = false ∧ bm.testBit 18 = false)
    (hout : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 10, 14, 17, 19, 20] : List ℕ),
      (graphMask p u).testBit k = bm.testBit k) :
    ∃ g : Fin 22, Nonempty (Frame11 p g) := by
  have hm_lt : graphMask p u < 2 ^ 21 := graphMask_lt p u
  have hpop : pop21 (graphMask p u) = 11 := by rw [pop21_graphMask p u hbij, h.eleven]
  have hgood := isGood11_graphMask h u hbij
  have hexp := expand10_eq_of_outer hm_lt hbm_lt hbm_in hout
  have hp10 := pop10_extract10_eq hpop hbm_pop hrem hbm_in hout
  have hx := allPow2_sound 10 0 _ hcheck (extract10 (graphMask p u)) (Nat.zero_le _) (extract10_lt _)
  dsimp only at hx
  rw [if_pos (by simp [hp10]), hexp, if_pos hgood] at hx
  exact frame_of_certOK hbij hx

/-! ## 5. Building the canonical vertex bijection in the 2 cases (`tips = 0` vs `tips ≥ 1`) -/

private lemma card_fan_eq_card_ports (p : Bias) (x : Player) :
    (fan p x).card = (ports p x).card := by
  classical
  apply Finset.card_bij (fun y _ => spoke x y)
  · intro y hy
    have hl := mem_fan.mp hy
    exact Finset.mem_filter.mpr ⟨hl.2, by simp [spoke, hl.1]⟩
  · intro y1 hy1 y2 hy2 heq
    have hl1 := mem_fan.mp hy1
    have hl2 := mem_fan.mp hy2
    have hv := congrArg Subtype.val heq
    simp only [spoke, dif_pos hl1.1, dif_pos hl2.1] at hv
    have hm : y1 ∈ ({x, y2} : Finset Player) := by rw [← hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hl1.1.symm
  · intro d hd
    obtain ⟨hlive, hmem⟩ := Finset.mem_filter.mp hd
    obtain ⟨a, b, hab, hval⟩ := Finset.card_eq_two.mp d.property
    have hm : x ∈ ({a, b} : Finset Player) := hval ▸ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · have hd_eq : spoke x b = d := Subtype.ext (by simp [spoke, hab, hval])
      exact ⟨b, mem_fan.mpr ⟨hab, hd_eq.symm ▸ hlive⟩, hd_eq⟩
    · have hd_eq : spoke x a = d := Subtype.ext (by simp [spoke, hab.symm, hval, Finset.pair_comm])
      exact ⟨a, mem_fan.mpr ⟨hab.symm, hd_eq.symm ▸ hlive⟩, hd_eq⟩

private lemma testBit_graphMask_iff (u : Fin 7 → Player) (i j : Fin 7) (hij : i < j) (b : Bool) :
    (graphMask p u).testBit (pairIdx i.val j.val) = b ↔ (if b then Link p (u i) (u j) else ¬Link p (u i) (u j)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Bool.not_eq_true, not_iff_not]
    exact testBit_graphMask p u i j hij
  · simp only [↓reduceIte]
    exact testBit_graphMask p u i j hij

private lemma inter_sdiff_card (R S : Finset Player) :
    (R ∩ S).card + (R \ S).card = R.card := by
  classical
  have hd : Disjoint (R ∩ S) (R \ S) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hu : (R ∩ S) ∪ (R \ S) = R := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ S <;> simp [h]
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma card_sdiff_sub {A B : Finset Player} (h : B ⊆ A) :
    (A \ B).card = A.card - B.card := by
  have hd : Disjoint (A \ B) B := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
  have hu : (A \ B) ∪ B = A := Finset.sdiff_union_of_subset h
  have := Finset.card_union_of_disjoint hd
  rw [hu] at this; omega

/-- Build a bijection `u : Fin 7 → Player` from 3 distinct vertices `y0, y1, y2` and a partition
`P, Q` of `univ \ {y0, y1, y2}`, placing `P` at `{1..P.card}` or `{2..1+P.card}` cleanly. -/
private lemma mk_bij_B {x0 x5 x6 : Player} {M N : Finset Player}
    (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h56 : x5 ≠ x6)
    (hMN_disj : Disjoint M N) (hMN_card : M.card + N.card = 4)
    (hM_ne : ∀ y ∈ M, y ≠ x0 ∧ y ≠ x5 ∧ y ≠ x6)
    (hN_ne : ∀ y ∈ N, y ≠ x0 ∧ y ≠ x5 ∧ y ≠ x6) :
    ∃ u : Fin 7 → Player, Function.Bijective u ∧ u 0 = x0 ∧ u 5 = x5 ∧ u 6 = x6 ∧
      (∀ i : Fin 7, 1 ≤ i.val → i.val ≤ M.card → u i ∈ M) ∧
      (∀ i : Fin 7, M.card + 1 ≤ i.val → i.val ≤ 4 → u i ∈ N) := by
  classical
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let eN : Fin N.card ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
  let u : Fin 7 → Player := fun i =>
    if h0 : i.val = 0 then x0
    else if h1 : i.val ≤ M.card then (eM ⟨i.val - 1, by omega⟩).val
    else if h2 : i.val ≤ 4 then (eN ⟨i.val - 1 - M.card, by omega⟩).val
    else if i.val = 5 then x5
    else x6
  have hu0 : u 0 = x0 := by simp [u]
  have hu5 : u 5 = x5 := by simp [u, show ¬(5 ≤ M.card) by omega]
  have hu6 : u 6 = x6 := by simp [u, show ¬(6 ≤ M.card) by omega]
  have huM : ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ M.card → u i ∈ M := fun i h1 h2 => by
    have h0 : i.val ≠ 0 := by omega
    dsimp only [u]; rw [dif_neg h0, dif_pos h2]
    exact (eM _).property
  have huN : ∀ i : Fin 7, M.card + 1 ≤ i.val → i.val ≤ 4 → u i ∈ N := fun i h1 h2 => by
    have h0 : i.val ≠ 0 := by omega
    have hnm : ¬i.val ≤ M.card := by omega
    dsimp only [u]; rw [dif_neg h0, dif_neg hnm, dif_pos h2]
    exact (eN _).property
  have hinj : Function.Injective u := by
    intro a b hab
    by_contra hne
    have hne_v : a.val ≠ b.val := fun h => hne (Fin.ext h)
    let class_of : Fin 7 → ℕ := fun i =>
      if i.val = 0 then 0 else if i.val ≤ M.card then 1 else if i.val ≤ 4 then 2 else if i.val = 5 then 3 else 4
    have hcls : class_of a = class_of b := by
      have hc : ∀ i : Fin 7,
          (class_of i = 0 → u i = x0) ∧
          (class_of i = 1 → u i ∈ M) ∧
          (class_of i = 2 → u i ∈ N) ∧
          (class_of i = 3 → u i = x5) ∧
          (class_of i = 4 → u i = x6) := fun i => by
        have hi := i.isLt
        dsimp only [class_of]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]
          exact ⟨fun _ => by simp only [u, h0, ↓reduceDIte], fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · by_cases h1 : i.val ≤ M.card
          · simp only [h0, h1, ↓reduceIte]
            exact ⟨fun h => by omega, fun _ => huM i (by omega) h1, fun h => by omega, fun h => by omega, fun h => by omega⟩
          · by_cases h2 : i.val ≤ 4
            · simp only [h0, h1, h2, ↓reduceIte]
              exact ⟨fun h => by omega, fun h => by omega, fun _ => huN i (by omega) h2, fun h => by omega, fun h => by omega⟩
            · by_cases h5 : i.val = 5
              · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h5]
                exact ⟨fun h => by omega, fun h => by omega, fun h => by omega,
                  fun _ => by dsimp only [u]; rw [dif_neg h0, dif_neg h1, dif_neg h2, if_pos h5],
                  fun h => by omega⟩
              · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h5]
                exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
                  fun _ => by dsimp only [u]; rw [dif_neg h0, dif_neg h1, dif_neg h2, if_neg h5]⟩
      have ha := hc a; have hb := hc b
      have hca : class_of a < 5 := by dsimp only [class_of]; split_ifs <;> omega
      have hcb : class_of b < 5 := by dsimp only [class_of]; split_ifs <;> omega
      interval_cases hka : class_of a <;> interval_cases hkb : class_of b
      all_goals try rfl
      · exact ((hM_ne _ (hb.2.1 rfl)).1 (hab.symm.trans (ha.1 rfl))).elim
      · exact ((hN_ne _ (hb.2.2.1 rfl)).1 (hab.symm.trans (ha.1 rfl))).elim
      · exact (h05 ((ha.1 rfl).symm.trans (hab.trans (hb.2.2.2.1 rfl)))).elim
      · exact (h06 ((ha.1 rfl).symm.trans (hab.trans (hb.2.2.2.2 rfl)))).elim
      · exact ((hM_ne _ (ha.2.1 rfl)).1 (hab.trans (hb.1 rfl))).elim
      · exact (Finset.disjoint_left.mp hMN_disj (ha.2.1 rfl) (hab ▸ hb.2.2.1 rfl)).elim
      · exact ((hM_ne _ (ha.2.1 rfl)).2.1 (hab.trans (hb.2.2.2.1 rfl))).elim
      · exact ((hM_ne _ (ha.2.1 rfl)).2.2 (hab.trans (hb.2.2.2.2 rfl))).elim
      · exact ((hN_ne _ (ha.2.2.1 rfl)).1 (hab.trans (hb.1 rfl))).elim
      · exact (Finset.disjoint_left.mp hMN_disj (hab ▸ hb.2.1 rfl) (ha.2.2.1 rfl)).elim
      · exact ((hN_ne _ (ha.2.2.1 rfl)).2.1 (hab.trans (hb.2.2.2.1 rfl))).elim
      · exact ((hN_ne _ (ha.2.2.1 rfl)).2.2 (hab.trans (hb.2.2.2.2 rfl))).elim
      · exact (h05 ((hb.1 rfl).symm.trans (hab.symm.trans (ha.2.2.2.1 rfl)))).elim
      · exact ((hM_ne _ (hb.2.1 rfl)).2.1 (hab.symm.trans (ha.2.2.2.1 rfl))).elim
      · exact ((hN_ne _ (hb.2.2.1 rfl)).2.1 (hab.symm.trans (ha.2.2.2.1 rfl))).elim
      · exact (h56 ((ha.2.2.2.1 rfl).symm.trans (hab.trans (hb.2.2.2.2 rfl)))).elim
      · exact (h06 ((hb.1 rfl).symm.trans (hab.symm.trans (ha.2.2.2.2 rfl)))).elim
      · exact ((hM_ne _ (hb.2.1 rfl)).2.2 (hab.symm.trans (ha.2.2.2.2 rfl))).elim
      · exact ((hN_ne _ (hb.2.2.1 rfl)).2.2 (hab.symm.trans (ha.2.2.2.2 rfl))).elim
      · exact (h56 ((hb.2.2.2.1 rfl).symm.trans (hab.symm.trans (ha.2.2.2.2 rfl)))).elim
    dsimp only [class_of] at hcls
    have ha7 := a.isLt; have hb7 := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · omega
    · simp only [ha0, hb0, ↓reduceIte] at hcls; split_ifs at hcls
    · simp only [ha0, hb0, ↓reduceIte] at hcls; split_ifs at hcls
    · simp only [ha0, hb0, ↓reduceIte] at hcls
      by_cases ha1 : a.val ≤ M.card <;> by_cases hb1 : b.val ≤ M.card
      · dsimp only [u] at hab
        rw [dif_neg ha0, dif_neg hb0, dif_pos ha1, dif_pos hb1] at hab
        have heq := congrArg Fin.val (eM.injective (Subtype.ext hab))
        dsimp only at heq; omega
      · simp only [ha1, hb1, ↓reduceIte] at hcls; split_ifs at hcls <;> omega
      · simp only [ha1, hb1, ↓reduceIte] at hcls; split_ifs at hcls <;> omega
      · simp only [ha1, hb1, ↓reduceIte] at hcls
        by_cases ha2 : a.val ≤ 4 <;> by_cases hb2 : b.val ≤ 4
        · dsimp only [u] at hab
          rw [dif_neg ha0, dif_neg hb0, dif_neg ha1, dif_neg hb1, dif_pos ha2, dif_pos hb2] at hab
          have heq := congrArg Fin.val (eN.injective (Subtype.ext hab))
          dsimp only at heq; omega
        · simp only [ha2, hb2, ↓reduceIte] at hcls; split_ifs at hcls <;> omega
        · simp only [ha2, hb2, ↓reduceIte] at hcls; split_ifs at hcls <;> omega
        · simp only [ha2, hb2, ↓reduceIte] at hcls
          by_cases ha5 : a.val = 5 <;> by_cases hb5 : b.val = 5
          · omega
          · rw [if_pos ha5, if_neg hb5] at hcls; exact absurd hcls (by decide)
          · rw [if_neg ha5, if_pos hb5] at hcls; exact absurd hcls (by decide)
          · omega
  exact ⟨u, Finite.injective_iff_bijective.mp hinj, hu0, hu5, hu6, huM, huN⟩

private lemma mk_bij_A {x0 x1 x6 : Player} {A B : Finset Player}
    (h01 : x0 ≠ x1) (h06 : x0 ≠ x6) (h16 : x1 ≠ x6)
    (hAB_disj : Disjoint A B) (hAB_card : A.card + B.card = 4)
    (hA_ne : ∀ y ∈ A, y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x6)
    (hB_ne : ∀ y ∈ B, y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x6) :
    ∃ u : Fin 7 → Player, Function.Bijective u ∧ u 0 = x0 ∧ u 1 = x1 ∧ u 6 = x6 ∧
      (∀ i : Fin 7, 2 ≤ i.val → i.val ≤ 1 + A.card → u i ∈ A) ∧
      (∀ i : Fin 7, 2 + A.card ≤ i.val → i.val ≤ 5 → u i ∈ B) := by
  obtain ⟨u', hbij', h0', h5', h6', hA', hB'⟩ :=
    mk_bij_B h01 h06 h16 hAB_disj hAB_card hA_ne hB_ne
  -- Shift indices: 0->0, 1->5, 2->1, 3->2, 4->3, 5->4, 6->6!
  let σ : Fin 7 → Fin 7 := ![0, 5, 1, 2, 3, 4, 6]
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp (by decide)
  refine ⟨u' ∘ σ, hbij'.comp hσ_bij, h0', h5', h6', ?_, ?_⟩
  · intro i h2 hle
    have hσ_val : (σ i).val = i.val - 1 := by fin_cases i <;> (simp [σ] at h2 hle ⊢; try omega)
    exact hA' (σ i) (by omega) (by omega)
  · intro i hge h5
    have hσ_val : (σ i).val = i.val - 1 := by fin_cases i <;> (simp [σ] at hge h5 ⊢; try omega)
    exact hB' (σ i) (by omega) (by omega)

theorem Conditions.classify (h : Conditions p) : ∃ g : Fin 22, Nonempty (Frame11 p g) := by
  classical
  have hmin : ∀ x : Player, 2 ≤ (ports p x).card := by
    intro x; by_contra! hn
    have hu := short_mem.mpr hn; rw [h.all] at hu; exact Finset.notMem_empty _ hu
  have hsum : ∑ x : Player, (ports p x).card = 22 := by
    have hs := slack_sum p
    have h1 : ∀ x : Player, slack p x = (ports p x).card + if x ∈ tips p then 1 else 0 := by
      intro x; unfold slack
      have hns : x ∉ short p := by rw [h.all]; exact Finset.notMem_empty _
      simp [hns]
    have h2 : ∑ x : Player, slack p x = (∑ x : Player, (ports p x).card) + (tips p).card := by
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_boole,
        Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h2, h.eleven, h.all, Finset.card_empty] at hs
    omega
  by_cases htip : (tips p).Nonempty
  · -- Case B: tips ≥ 1
    obtain ⟨x0, hx0⟩ := htip
    have hx0_deg : (ports p x0).card = 2 := tip_mem.mp hx0
    have hx0_fan : (fan p x0).card = 2 := by rw [card_fan_eq_card_ports, hx0_deg]
    obtain ⟨x6, hx6_high, hlink06⟩ := h.attach x0 hx0
    have hx6_mem : x6 ∈ fan p x0 := mem_fan.mpr hlink06
    have herase : ((fan p x0).erase x6).card = 1 := by
      rw [Finset.card_erase_of_mem hx6_mem, hx0_fan]
    obtain ⟨x5, hx5_eq⟩ := Finset.card_eq_one.mp herase
    have hx5_er : x5 ∈ (fan p x0).erase x6 := by rw [hx5_eq]; simp
    have hx56 : x5 ≠ x6 := (Finset.mem_erase.mp hx5_er).1
    have hlink05 : Link p x0 x5 := mem_fan.mp (Finset.mem_erase.mp hx5_er).2
    have hfan0 : fan p x0 = {x5, x6} := by
      ext y; constructor
      · intro hy
        by_cases h6 : y = x6
        · simp [h6]
        · have : y ∈ (fan p x0).erase x6 := Finset.mem_erase.mpr ⟨h6, hy⟩
          rw [hx5_eq, Finset.mem_singleton] at this; simp [this]
      · intro hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_fan.mpr hlink05
        · exact hx6_mem
    have hlink56 : Link p x5 x6 := h.closed x0 x5 x6 hx0_deg hlink05 hlink06 hx56
    let T3 : Finset Player := {x0, x5, x6}
    have hT3 : T3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx56]
      simp [hlink05.1, hlink06.1]
    let R : Finset Player := Finset.univ \ T3
    have hR : R.card = 4 := by
      rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT3]
    let N : Finset Player := R ∩ fan p x6
    let M : Finset Player := R \ fan p x6
    have hMN_disj : Disjoint M N := Finset.disjoint_left.mpr fun y h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hMN_card : M.card + N.card = 4 := by
      have := inter_sdiff_card R (fan p x6)
      change N.card + M.card = R.card at this; omega
    have hN_card : N.card + 2 = (ports p x6).card := by
      have hf6 : fan p x6 = N ∪ {x0, x5} := by
        ext y; simp only [N, R, T3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          by_cases h0 : y = x0
          · exact .inr (.inl h0)
          · by_cases h5 : y = x5
            · exact .inr (.inr h5)
            · have h6 : y ≠ x6 := (mem_fan.mp hy).1.symm
              exact .inl ⟨by tauto, hy⟩
        · rintro (⟨_, hy⟩ | rfl | rfl)
          · exact hy
          · exact mem_fan.mpr hlink06.flip
          · exact mem_fan.mpr hlink56.flip
      have hdisj : Disjoint N {x0, x5} := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy1).1).2
        simp only [T3, Finset.mem_insert, Finset.mem_singleton] at this hy2; tauto
      rw [← card_fan_eq_card_ports, hf6, Finset.card_union_of_disjoint hdisj,
        Finset.card_pair hlink05.1]
    have hx6_ge4 : 4 ≤ (ports p x6).card := TenGraph.high_mem.mp hx6_high
    have hN_range : N.card = 2 ∨ N.card = 3 ∨ N.card = 4 := by omega
    have hR_ne : ∀ y ∈ R, y ≠ x0 ∧ y ≠ x5 ∧ y ≠ x6 := fun y hy => by
      have hnt := (Finset.mem_sdiff.mp hy).2
      simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hnt; tauto
    obtain ⟨u, hu_bij, hu0, hu5, hu6, huM, huN⟩ :=
      mk_bij_B hlink05.1 hlink06.1 hx56 hMN_disj hMN_card
        (fun y hy => hR_ne y (Finset.mem_sdiff.mp hy).1)
        (fun y hy => hR_ne y (Finset.mem_inter.mp hy).1)
    have hnot0 : ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 4 → ¬Link p (u 0) (u i) := fun i hi1 hi4 hl => by
      have hm : u i ∈ fan p x0 := by rw [← hu0]; exact mem_fan.mpr hl
      rw [hfan0, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h5 | h6
      · have := congrArg Fin.val (hu_bij.1 (h5.trans hu5.symm)); omega
      · have := congrArg Fin.val (hu_bij.1 (h6.trans hu6.symm)); omega
    have h6M : ∀ i : Fin 7, 1 ≤ i.val → i.val ≤ M.card → ¬Link p (u i) (u 6) := fun i h1 h2 hl =>
      (Finset.mem_sdiff.mp (huM i h1 h2)).2 (mem_fan.mpr (by rw [← hu6]; exact hl.flip))
    have h6N : ∀ i : Fin 7, M.card + 1 ≤ i.val → i.val ≤ 4 → Link p (u i) (u 6) := fun i h1 h2 => by
      rw [hu6]; exact (mem_fan.mp (Finset.mem_inter.mp (huN i h1 h2)).2).flip
    rcases hN_range with hk2 | hk3 | hk4
    · refine classify_of_base h u hu_bij ok_B2 (by decide) (by decide) (by decide) (by decide) ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (testBit_graphMask_iff u 0 1 (by decide) false).mpr (hnot0 1 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 2 (by decide) false).mpr (hnot0 2 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 3 (by decide) false).mpr (hnot0 3 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 4 (by decide) false).mpr (hnot0 4 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 5 (by decide) true).mpr (by rw [hu0, hu5]; exact hlink05)
      · exact (testBit_graphMask_iff u 0 6 (by decide) true).mpr (by rw [hu0, hu6]; exact hlink06)
      · exact (testBit_graphMask_iff u 1 6 (by decide) false).mpr (h6M 1 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 2 6 (by decide) false).mpr (h6M 2 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 3 6 (by decide) true).mpr (h6N 3 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 4 6 (by decide) true).mpr (h6N 4 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 5 6 (by decide) true).mpr (by rw [hu5, hu6]; exact hlink56)
    · refine classify_of_base h u hu_bij ok_B3 (by decide) (by decide) (by decide) (by decide) ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (testBit_graphMask_iff u 0 1 (by decide) false).mpr (hnot0 1 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 2 (by decide) false).mpr (hnot0 2 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 3 (by decide) false).mpr (hnot0 3 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 4 (by decide) false).mpr (hnot0 4 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 5 (by decide) true).mpr (by rw [hu0, hu5]; exact hlink05)
      · exact (testBit_graphMask_iff u 0 6 (by decide) true).mpr (by rw [hu0, hu6]; exact hlink06)
      · exact (testBit_graphMask_iff u 1 6 (by decide) false).mpr (h6M 1 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 2 6 (by decide) true).mpr (h6N 2 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 3 6 (by decide) true).mpr (h6N 3 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 4 6 (by decide) true).mpr (h6N 4 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 5 6 (by decide) true).mpr (by rw [hu5, hu6]; exact hlink56)
    · refine classify_of_base h u hu_bij ok_B4 (by decide) (by decide) (by decide) (by decide) ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (testBit_graphMask_iff u 0 1 (by decide) false).mpr (hnot0 1 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 2 (by decide) false).mpr (hnot0 2 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 3 (by decide) false).mpr (hnot0 3 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 4 (by decide) false).mpr (hnot0 4 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 0 5 (by decide) true).mpr (by rw [hu0, hu5]; exact hlink05)
      · exact (testBit_graphMask_iff u 0 6 (by decide) true).mpr (by rw [hu0, hu6]; exact hlink06)
      · exact (testBit_graphMask_iff u 1 6 (by decide) true).mpr (h6N 1 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 2 6 (by decide) true).mpr (h6N 2 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 3 6 (by decide) true).mpr (h6N 3 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 4 6 (by decide) true).mpr (h6N 4 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 5 6 (by decide) true).mpr (by rw [hu5, hu6]; exact hlink56)
  · -- Case A: tips = ∅ => unique vertex x6 of deg 4, all others deg 3
    have hge3 : ∀ x : Player, 3 ≤ (ports p x).card := fun x => by
      have h2 := hmin x
      by_contra! hlt
      exact htip ⟨x, tip_mem.mpr (by omega)⟩
    have hex4 : ∃ x6 : Player, (ports p x6).card = 4 ∧ ∀ y, y ≠ x6 → (ports p y).card = 3 := by
      have hex : ∃ x6 : Player, 4 ≤ (ports p x6).card := by
        by_contra! hall
        have hle : ∑ x : Player, (ports p x).card ≤ ∑ _ : Player, 3 :=
          Finset.sum_le_sum fun x _ => by have := hall x; omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        omega
      obtain ⟨x6, hx6⟩ := hex
      have hrest : 18 ≤ ∑ y ∈ Finset.univ.erase x6, (ports p y).card := by
        calc 18 = ∑ _ ∈ Finset.univ.erase x6, 3 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]; rfl
          _ ≤ ∑ y ∈ Finset.univ.erase x6, (ports p y).card := Finset.sum_le_sum fun y _ => hge3 y
      have hsplit : (ports p x6).card + ∑ y ∈ Finset.univ.erase x6, (ports p y).card = 22 := by
        rw [Finset.add_sum_erase _ (fun y => (ports p y).card) (Finset.mem_univ x6), hsum]
      refine ⟨x6, by omega, fun y hy => ?_⟩
      have hge := hge3 y
      by_contra hne3
      have hmem : y ∈ Finset.univ.erase x6 := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩
      have hrest2 : 15 ≤ ∑ z ∈ (Finset.univ.erase x6).erase y, (ports p z).card := by
        calc 15 = ∑ _ ∈ (Finset.univ.erase x6).erase y, 3 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hmem,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
          _ ≤ ∑ z ∈ (Finset.univ.erase x6).erase y, (ports p z).card := Finset.sum_le_sum fun z _ => hge3 z
      have hsp2 : (ports p y).card + ∑ z ∈ (Finset.univ.erase x6).erase y, (ports p z).card =
          ∑ z ∈ Finset.univ.erase x6, (ports p z).card :=
        Finset.add_sum_erase _ (fun z => (ports p z).card) hmem
      omega
    obtain ⟨x6, hx6_4, hdeg3⟩ := hex4
    let F6 : Finset Player := fan p x6
    have hF6 : F6.card = 4 := by rw [card_fan_eq_card_ports, hx6_4]
    have hx6_notF6 : x6 ∉ F6 := fun hm => (mem_fan.mp hm).1 rfl
    let NF6 : Finset Player := (Finset.univ.erase x6) \ F6
    have hNF6 : NF6.card = 2 := by
      have hsub : F6 ⊆ Finset.univ.erase x6 := fun y hy =>
        Finset.mem_erase.mpr ⟨(mem_fan.mp hy).1.symm, Finset.mem_univ _⟩
      rw [card_sdiff_sub hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, hF6]
    obtain ⟨x0, x1, hx01, hNF6_eq⟩ := Finset.card_eq_two.mp hNF6
    have hx0_NF6 : x0 ∈ NF6 := by rw [hNF6_eq]; simp
    have hx1_NF6 : x1 ∈ NF6 := by rw [hNF6_eq]; simp
    have hx06 : x0 ≠ x6 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx0_NF6).1).1
    have hx16 : x1 ≠ x6 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1_NF6).1).1
    have hnlink06 : ¬Link p x0 x6 := fun hl => (Finset.mem_sdiff.mp hx0_NF6).2 (mem_fan.mpr hl.flip)
    have hnlink16 : ¬Link p x1 x6 := fun hl => (Finset.mem_sdiff.mp hx1_NF6).2 (mem_fan.mpr hl.flip)
    have hx0_deg3 : (fan p x0).card = 3 := by rw [card_fan_eq_card_ports, hdeg3 x0 hx06]
    let A : Finset Player := F6 ∩ fan p x0
    let B : Finset Player := F6 \ fan p x0
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun y h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hAB_card : A.card + B.card = 4 := by
      have := inter_sdiff_card F6 (fan p x0)
      change A.card + B.card = F6.card at this; omega
    have hF6_ne : ∀ y ∈ F6, y ≠ x0 ∧ y ≠ x1 ∧ y ≠ x6 := fun y hy =>
      ⟨fun he => (Finset.mem_sdiff.mp hx0_NF6).2 (he ▸ hy),
       fun he => (Finset.mem_sdiff.mp hx1_NF6).2 (he ▸ hy),
       fun he => hx6_notF6 (he ▸ hy)⟩
    obtain ⟨u, hu_bij, hu0, hu1, hu6, huA, huB⟩ :=
      mk_bij_A hx01 hx06 hx16 hAB_disj hAB_card
        (fun y hy => hF6_ne y (Finset.mem_inter.mp hy).1)
        (fun y hy => hF6_ne y (Finset.mem_sdiff.mp hy).1)
    have hfan0_sub : fan p x0 ⊆ F6 ∪ {x1} := fun y hy => by
      have hy0 : y ≠ x0 := (mem_fan.mp hy).1.symm
      have hy6 : y ≠ x6 := fun he => hnlink06 (he ▸ mem_fan.mp hy)
      by_cases hyF : y ∈ F6
      · exact Finset.mem_union_left _ hyF
      · have hyN : y ∈ NF6 := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy6, Finset.mem_univ _⟩, hyF⟩
        rw [hNF6_eq, Finset.mem_insert, Finset.mem_singleton] at hyN
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (hyN.resolve_left hy0))
    have h6F : ∀ i : Fin 7, 2 ≤ i.val → i.val ≤ 5 → Link p (u i) (u 6) := fun i hi2 hi5 => by
      have hm : u i ∈ F6 := by
        by_cases hle : i.val ≤ 1 + A.card
        · exact (Finset.mem_inter.mp (huA i hi2 hle)).1
        · exact (Finset.mem_sdiff.mp (huB i (by omega) hi5)).1
      rw [hu6]; exact (mem_fan.mp hm).flip
    have h0A : ∀ i : Fin 7, 2 ≤ i.val → i.val ≤ 1 + A.card → Link p (u 0) (u i) := fun i h2 hle => by
      rw [hu0]; exact mem_fan.mp (Finset.mem_inter.mp (huA i h2 hle)).2
    have h0B : ∀ i : Fin 7, 2 + A.card ≤ i.val → i.val ≤ 5 → ¬Link p (u 0) (u i) := fun i hge h5 hl =>
      (Finset.mem_sdiff.mp (huB i hge h5)).2 (mem_fan.mpr (hu0 ▸ hl))
    by_cases h01 : Link p x0 x1
    · have ha2 : A.card = 2 := by
        have hfan0_eq : fan p x0 = A ∪ {x1} := by
          ext y; constructor
          · intro hy
            rcases Finset.mem_union.mp (hfan0_sub hy) with hF | h1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hF, hy⟩)
            · exact Finset.mem_union_right _ h1
          · intro hy
            rcases Finset.mem_union.mp hy with hA | h1
            · exact (Finset.mem_inter.mp hA).2
            · rw [Finset.mem_singleton.mp h1]; exact mem_fan.mpr h01
        have hdisj : Disjoint A {x1} := Finset.disjoint_singleton_right.mpr
          fun hA => (Finset.mem_sdiff.mp hx1_NF6).2 (Finset.mem_inter.mp hA).1
        have hc : (fan p x0).card = A.card + 1 := by
          rw [hfan0_eq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        omega
      refine classify_of_base h u hu_bij ok_A1 (by decide) (by decide) (by decide) (by decide) ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (testBit_graphMask_iff u 0 1 (by decide) true).mpr (by rw [hu0, hu1]; exact h01)
      · exact (testBit_graphMask_iff u 0 2 (by decide) true).mpr (h0A 2 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 0 3 (by decide) true).mpr (h0A 3 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 0 4 (by decide) false).mpr (h0B 4 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 0 5 (by decide) false).mpr (h0B 5 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 0 6 (by decide) false).mpr (by rw [hu0, hu6]; exact hnlink06)
      · exact (testBit_graphMask_iff u 1 6 (by decide) false).mpr (by rw [hu1, hu6]; exact hnlink16)
      · exact (testBit_graphMask_iff u 2 6 (by decide) true).mpr (h6F 2 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 3 6 (by decide) true).mpr (h6F 3 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 4 6 (by decide) true).mpr (h6F 4 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 5 6 (by decide) true).mpr (h6F 5 (by decide) (by decide))
    · have ha3 : A.card = 3 := by
        have hfan0_eq : fan p x0 = A := by
          ext y; constructor
          · intro hy
            rcases Finset.mem_union.mp (hfan0_sub hy) with hF | h1
            · exact Finset.mem_inter.mpr ⟨hF, hy⟩
            · exact (h01 (Finset.mem_singleton.mp h1 ▸ mem_fan.mp hy)).elim
          · intro hy; exact (Finset.mem_inter.mp hy).2
        rw [hfan0_eq] at hx0_deg3; exact hx0_deg3
      refine classify_of_base h u hu_bij ok_A2 (by decide) (by decide) (by decide) (by decide) ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (testBit_graphMask_iff u 0 1 (by decide) false).mpr (by rw [hu0, hu1]; exact h01)
      · exact (testBit_graphMask_iff u 0 2 (by decide) true).mpr (h0A 2 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 0 3 (by decide) true).mpr (h0A 3 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 0 4 (by decide) true).mpr (h0A 4 (by decide) (by omega))
      · exact (testBit_graphMask_iff u 0 5 (by decide) false).mpr (h0B 5 (by omega) (by decide))
      · exact (testBit_graphMask_iff u 0 6 (by decide) false).mpr (by rw [hu0, hu6]; exact hnlink06)
      · exact (testBit_graphMask_iff u 1 6 (by decide) false).mpr (by rw [hu1, hu6]; exact hnlink16)
      · exact (testBit_graphMask_iff u 2 6 (by decide) true).mpr (h6F 2 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 3 6 (by decide) true).mpr (h6F 3 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 4 6 (by decide) true).mpr (h6F 4 (by decide) (by decide))
      · exact (testBit_graphMask_iff u 5 6 (by decide) true).mpr (h6F 5 (by decide) (by decide))

end

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenGraph
