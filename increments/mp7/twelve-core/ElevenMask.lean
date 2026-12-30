import ElevenSWAR
import MaskOrder

/-! # Fast 10-bit Sync Mask Engine, Extended 7-Player `Proof7`, and Unified Refutation Bridge

Provides:
1. Precomputed `Z0..Z9`, `O0..O9` fast bitwise operations (`fpin`, `fsame`, `fmove`, `fopt`,
   `fforget`, `fcut`, `proper7Fast`, `fvalid7`) provably identical to `Bundles.Masks`.
2. Extended 7-player `Proof7` (`.wire`, `.merge`, `.order`) with `sound7`.
3. Fast O(1)-per-vertex bitwise 11→10 sync mask builder (`CodeCtx`, `syncPair`) with generic
   automatic monotonicity (`syncH10_mono`) — eliminating per-table `upward` checks.
4. Unified `ElevenSpec` with `flip : Bool` (avoiding `Least.flip`), powering all four
   refutation modes (`proof7_false`, `order_lt`, `checkCycleSteps_sound`, `swar_false`)
   and the generic batch verifier `checkTableCert` for all 67,493 canonical tables across `G0..G21`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenMask
open BinaryReduction BinaryReduction.Rigidity Wire
open Bundles.Masks (Idx X read topBits jump zeros neg read_pin same read_same
  read_and read_or read_neg read_zero read_one read_top touches forget cut_sound ind_mono
  move option option_moves option_mono)
open Bundles.Ordered (Tree)
open ElevenGraph (canonMask pairIdx Frame11)
open ElevenSWAR (pow3 SWARTree checkSWAR TipCond swar_bound)

set_option exponentiation.threshold 1100

/-! ## 1. Precomputed Fast 10-bit Bitwise Mask Operations -/

def Z0 : ℕ := zeros 0
def Z1 : ℕ := zeros 1
def Z2 : ℕ := zeros 2
def Z3 : ℕ := zeros 3
def Z4 : ℕ := zeros 4
def Z5 : ℕ := zeros 5
def Z6 : ℕ := zeros 6
def Z7 : ℕ := zeros 7
def Z8 : ℕ := zeros 8
def Z9 : ℕ := zeros 9

def O0 : ℕ := neg Z0
def O1 : ℕ := neg Z1
def O2 : ℕ := neg Z2
def O3 : ℕ := neg Z3
def O4 : ℕ := neg Z4
def O5 : ℕ := neg Z5
def O6 : ℕ := neg Z6
def O7 : ℕ := neg Z7
def O8 : ℕ := neg Z8
def O9 : ℕ := neg Z9

def getZ (i : Idx) : ℕ :=
  match i.val with
  | 0 => Z0 | 1 => Z1 | 2 => Z2 | 3 => Z3 | 4 => Z4
  | 5 => Z5 | 6 => Z6 | 7 => Z7 | 8 => Z8 | _ => Z9

def getO (i : Idx) : ℕ :=
  match i.val with
  | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4
  | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | _ => O9

def getJ (i : Idx) : ℕ :=
  match i.val with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 512

lemma getZ_eq (i : Idx) : getZ i = zeros i := by fin_cases i <;> rfl
lemma getO_eq (i : Idx) : getO i = neg (zeros i) := by fin_cases i <;> rfl
lemma getJ_eq (i : Idx) : getJ i = jump i := by fin_cases i <;> rfl

def fpin (i : Idx) (b : Bool) (m : ℕ) : ℕ :=
  let z := getZ i
  let o := getO i
  let j := getJ i
  if b then (m &&& o) ||| ((m >>> j) &&& z)
  else (m &&& z) ||| ((m <<< j) &&& o)

lemma fpin_eq (i : Idx) (b : Bool) (m : ℕ) : fpin i b m = Bundles.Masks.pin i b m := by
  unfold fpin Bundles.Masks.pin Bundles.Masks.high Bundles.Masks.low
  rw [getZ_eq, getO_eq, getJ_eq]

def fsame (i j : Idx) (m : ℕ) : ℕ :=
  (fpin j false m &&& getZ i) ||| (fpin j true m &&& getO i)

lemma fsame_eq (i j : Idx) (m : ℕ) : fsame i j m = same i j m := by
  unfold fsame same
  rw [fpin_eq, fpin_eq, getZ_eq, getO_eq]

def fmove (i j : Idx) (m : ℕ) : ℕ :=
  let zi := getZ i; let oi := getO i
  let zj := getZ j; let oj := getO j
  let lo := zi &&& oj
  let hi := oi &&& zj
  let gain := fpin i false (fpin j true m)
  let keep := fpin i true (fpin j false m)
  (m &&& (neg lo ||| keep)) ||| (hi &&& gain)

lemma fmove_eq (i j : Idx) (m : ℕ) : fmove i j m = move i j m := by
  unfold fmove move
  rw [getZ_eq, getO_eq, getZ_eq, getO_eq, fpin_eq, fpin_eq, fpin_eq, fpin_eq]

def fopt (i j : Idx) (b : Bool) (m : ℕ) : ℕ :=
  if b then fmove i j m else m

lemma fopt_eq (i j : Idx) (b : Bool) (m : ℕ) : fopt i j b m = option i j b m := by
  unfold fopt option; cases b <;> simp [fmove_eq]

def fforget (v m : ℕ) : ℕ :=
  let m := if v.testBit 0 then m else (m &&& O0) ||| ((m >>> 1) &&& Z0)
  let m := if v.testBit 1 then m else (m &&& O1) ||| ((m >>> 2) &&& Z1)
  let m := if v.testBit 2 then m else (m &&& O2) ||| ((m >>> 4) &&& Z2)
  let m := if v.testBit 3 then m else (m &&& O3) ||| ((m >>> 8) &&& Z3)
  let m := if v.testBit 4 then m else (m &&& O4) ||| ((m >>> 16) &&& Z4)
  let m := if v.testBit 5 then m else (m &&& O5) ||| ((m >>> 32) &&& Z5)
  let m := if v.testBit 6 then m else (m &&& O6) ||| ((m >>> 64) &&& Z6)
  let m := if v.testBit 7 then m else (m &&& O7) ||| ((m >>> 128) &&& Z7)
  let m := if v.testBit 8 then m else (m &&& O8) ||| ((m >>> 256) &&& Z8)
  if v.testBit 9 then m else (m &&& O9) ||| ((m >>> 512) &&& Z9)

lemma fforget_eq (v m : ℕ) : fforget v m = forget v m := by
  have hfr : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  rw [forget, hfr]
  simp only [List.foldl_cons, List.foldl_nil, Bundles.Masks.lower, touches, Bundles.Masks.pin]
  rfl

def fcut (H T v : ℕ) : Bool := ((fforget v H) &&& T) == 0

lemma fcut_eq (H T v : ℕ) : fcut H T v = Bundles.Masks.cut H T v := by
  unfold fcut Bundles.Masks.cut; rw [fforget_eq]

/-- Bitwise parallel popcount ≤ 2 check across 7 cut masks `c0..c6`. -/
def proper7Fast (c0 c1 c2 c3 c4 c5 c6 : ℕ) : Bool :=
  let o1 := c0 ||| c1; let t1 := c0 &&& c1
  let b2 := t1 &&& c2; let t2 := t1 ||| (o1 &&& c2); let o2 := o1 ||| c2
  let b3 := b2 ||| (t2 &&& c3); let t3 := t2 ||| (o2 &&& c3); let o3 := o2 ||| c3
  let b4 := b3 ||| (t3 &&& c4); let t4 := t3 ||| (o3 &&& c4); let o4 := o3 ||| c4
  let b5 := b4 ||| (t4 &&& c5); let t5 := t4 ||| (o4 &&& c5)
  let b6 := b5 ||| (t5 &&& c6)
  b6 == 0

private lemma proper7Fast_bool (a0 a1 a2 a3 a4 a5 a6 : Bool)
    (h : (let o1 := a0 || a1; let t1 := a0 && a1
          let b2 := t1 && a2; let t2 := t1 || (o1 && a2); let o2 := o1 || a2
          let b3 := b2 || (t2 && a3); let t3 := t2 || (o2 && a3); let o3 := o2 || a3
          let b4 := b3 || (t3 && a4); let t4 := t3 || (o3 && a4); let o4 := o3 || a4
          let b5 := b4 || (t4 && a5); let t5 := t4 || (o4 && a5)
          let b6 := b5 || (t5 && a6); b6) = false) :
    (Finset.univ.filter fun i : Fin 7 => ![a0, a1, a2, a3, a4, a5, a6] i = true).card ≤ 2 := by
  revert a0 a1 a2 a3 a4 a5 a6 h
  decide

private lemma legal7Fast {c0 c1 c2 c3 c4 c5 c6 : ℕ}
    (h : proper7Fast c0 c1 c2 c3 c4 c5 c6 = true) :
    ∃ u : Idx → Die 7, ∀ j i, touches (![c0, c1, c2, c3, c4, c5, c6] i) j = true → i ∈ (u j).val := by
  have H (j : Idx) : ∃ d : Die 7, ∀ i, touches (![c0, c1, c2, c3, c4, c5, c6] i) j = true → i ∈ d.val := by
    let V : Finset (Fin 7) := Finset.univ.filter fun i => touches (![c0, c1, c2, c3, c4, c5, c6] i) j = true
    have he := congrArg (fun z : ℕ => z.testBit j.val) (beq_iff_eq.mp h)
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit] at he
    have hV : V.card ≤ 2 := by
      have h0 := proper7Fast_bool (c0.testBit j.val) (c1.testBit j.val) (c2.testBit j.val)
        (c3.testBit j.val) (c4.testBit j.val) (c5.testBit j.val) (c6.testBit j.val) he
      have hV_eq : V = Finset.univ.filter fun i : Fin 7 =>
          ![c0.testBit j.val, c1.testBit j.val, c2.testBit j.val, c3.testBit j.val,
            c4.testBit j.val, c5.testBit j.val, c6.testBit j.val] i = true := by
        dsimp only [V]; congr 1; funext i; fin_cases i <;> rfl
      rw [hV_eq]; exact h0
    obtain ⟨T, hT, _, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ V) hV (by simp)
    exact ⟨⟨T, hc⟩, fun i hi => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  exact Classical.axiomOfChoice H

def fvalid7 (c0 c1 c2 c3 c4 c5 c6 H T : ℕ) : Bool :=
  proper7Fast c0 c1 c2 c3 c4 c5 c6 &&
    fcut H T c0 && fcut H T c1 && fcut H T c2 && fcut H T c3 &&
    fcut H T c4 && fcut H T c5 && fcut H T c6

private theorem wired7Fast {H T c0 c1 c2 c3 c4 c5 c6 : ℕ}
    (h : fvalid7 c0 c1 c2 c3 c4 c5 c6 H T = true) (hf : Monotone (read H)) :
    Tree 7 Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  simp only [fvalid7, Bool.and_eq_true, fcut_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨u, hu⟩ := legal7Fast hp
  have hc (i : Fin 7) : Bundles.Masks.cut H T (![c0, c1, c2, c3, c4, c5, c6] i) = true := by
    fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  refine Tree.leaf u ?_ ?_ ?_
  · intro x y hx hy i _
    have hx' : read H x = true := by by_contra hn; simp [Bundles.ind, hn] at hx
    have hy' : read T y = true := by by_contra hn; simp [Bundles.ind, hn] at hy
    obtain ⟨j, hj, hx1, hy1⟩ := cut_sound (hc i) hf x y hx' hy'
    exact ⟨j, hu j i hj, by simp [hx1, hy1]⟩
  · intro x; simp only [Function.comp_apply, Bundles.ind]; split <;> norm_num
  · intro x; simp only [Function.comp_apply, Bundles.ind]; split <;> norm_num

/-! ## 2. Extended 7-Player `Proof7` (with `.wire`, `.merge`, `.order`) -/

inductive Proof7 where
  | wire (c0 c1 c2 c3 c4 c5 c6 : ℕ)
  | merge (i j : Idx) (same lowI highI lowJ highJ : Proof7)
  | order (i j : Idx) (h1 t1 : Bool) (p1 : Proof7) (h2 t2 : Bool) (p2 : Proof7)

def verify7 : Proof7 → ℕ → ℕ → Bool
  | .wire c0 c1 c2 c3 c4 c5 c6, H, T => fvalid7 c0 c1 c2 c3 c4 c5 c6 H T
  | .merge i j s l r u v, H, T =>
    i != j &&
      verify7 s (fsame i j H) (fsame i j T) &&
      verify7 l (fpin i false H) (fpin i false T) &&
      verify7 r (fpin i true H) (fpin i true T) &&
      verify7 u (fpin j false H) (fpin j false T) &&
      verify7 v (fpin j true H) (fpin j true T)
  | .order i j h1 t1 p1 h2 t2 p2, H, T =>
    verify7 p1 (fopt i j h1 H) (fopt i j t1 T) &&
      verify7 p2 (fopt j i h2 H) (fopt j i t2 T)

theorem sound7 {H T : ℕ} {P : Proof7} (hc : verify7 P H T = true) (hf : Monotone (read H)) :
    Tree 7 Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  induction P generalizing H T with
  | wire c0 c1 c2 c3 c4 c5 c6 =>
    exact wired7Fast hc hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify7, Bool.and_eq_true, bne_iff_ne, fsame_eq, fpin_eq] at hc
    obtain ⟨⟨⟨⟨⟨hne, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    refine Tree.step i j hne (ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs h1 (by rw [read_same]; exact hf.comp (Bundles.Ordered.same_mono _ _))
      rw [read_same, read_same] at hh; exact hh
    · intro b; cases b
      · have hh := hl h2 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
      · have hh := hr h3 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
    · intro b; cases b
      · have hh := hu h4 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
      · have hh := hv h5 (by rw [read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rw [read_pin, read_pin] at hh; exact hh
  | order i j h1 t1 p1 h2 t2 p2 hp1 hp2 =>
    simp only [verify7, Bool.and_eq_true, fopt_eq] at hc
    exact Tree.order i j (option_moves i j h1 H) (option_moves i j t1 T)
      (option_moves j i h2 H) (option_moves j i t2 T)
      (hp1 hc.1 (option_mono i j h1 hf)) (hp2 hc.2 (option_mono j i h2 hf))

/-! ## 3. Canonical Graph Edge Indexing & Fast 11→10 Bitwise Sync Masks -/

def allPairs21 : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
   (1,2),(1,3),(1,4),(1,5),(1,6),
   (2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),
   (4,5),(4,6),
   (5,6)]

def edgeList (g : Fin 22) : List (Fin 7 × Fin 7) :=
  allPairs21.filter fun p => (canonMask g).testBit (pairIdx p.1.val p.2.val)

lemma edgeList_len (g : Fin 22) : (edgeList g).length = 11 := by
  fin_cases g <;> decide

def edgeEnds (g : Fin 22) (e : Fin 11) : Fin 7 × Fin 7 :=
  (edgeList g)[e.val]'(by rw [edgeList_len]; exact e.isLt)

lemma edgeEnds_lt (g : Fin 22) (e : Fin 11) : (edgeEnds g e).1 < (edgeEnds g e).2 := by
  revert g e; decide

lemma edgeEnds_bit (g : Fin 22) (e : Fin 11) :
    (canonMask g).testBit (pairIdx (edgeEnds g e).1.val (edgeEnds g e).2.val) = true := by
  revert g e; decide

lemma edgeEnds_inj (g : Fin 22) {e1 e2 : Fin 11} (h : edgeEnds g e1 = edgeEnds g e2) : e1 = e2 := by
  have hall : ∀ (g : Fin 22) (a b : Fin 11), edgeEnds g a = edgeEnds g b → a = b := by decide
  exact hall g e1 e2 h

lemma edgeEnds_surj (g : Fin 22) {a b : Fin 7} (hab : a < b)
    (hbit : (canonMask g).testBit (pairIdx a.val b.val) = true) :
    ∃ e : Fin 11, edgeEnds g e = (a, b) := by
  have hall : ∀ (g : Fin 22) (a b : Fin 7), a < b →
      (canonMask g).testBit (pairIdx a.val b.val) = true →
      ∃ e : Fin 11, edgeEnds g e = (a, b) := by decide
  exact hall g a b hab hbit

def edgeLab (code : ℕ) (e : Fin 11) : ℕ := (code / pow3 e.val) % 3

def drop11 (sj : Fin 11) (k : Idx) : Fin 11 :=
  if h : k.val < sj.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

lemma drop11_ne (sj : Fin 11) (k : Idx) : drop11 sj k ≠ sj := by
  unfold drop11
  split_ifs with h
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this; omega

lemma drop11_inj (sj : Fin 11) : Function.Injective (drop11 sj) := by
  intro a b h
  unfold drop11 at h
  split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; ext; omega)

def syncIdx (si sj : Fin 11) (h : si < sj) (e : Fin 11) : Idx :=
  if he : e = sj then ⟨si.val, by have := h; omega⟩
  else if hlt : e.val < sj.val then ⟨e.val, by omega⟩
  else ⟨e.val - 1, by have := e.isLt; omega⟩

lemma syncIdx_drop11 (si sj : Fin 11) (h : si < sj) (k : Idx) :
    syncIdx si sj h (drop11 sj k) = k := by
  unfold syncIdx
  rw [dif_neg (drop11_ne sj k)]
  unfold drop11
  by_cases hk : k.val < sj.val
  · simp only [dif_pos hk]
  · simp only [dif_neg hk]
    have hge : ¬(k.val + 1 < sj.val) := by omega
    rw [dif_neg hge]; ext; simp

lemma syncIdx_sj (si sj : Fin 11) (h : si < sj) :
    syncIdx si sj h sj = ⟨si.val, by have := h; omega⟩ := by
  unfold syncIdx; simp

lemma syncIdx_si (si sj : Fin 11) (h : si < sj) :
    syncIdx si sj h si = ⟨si.val, by have := h; omega⟩ := by
  unfold syncIdx
  have hlt : si.val < sj.val := h
  rw [dif_neg h.ne, dif_pos hlt]

lemma drop11_syncIdx_of_ne (si sj : Fin 11) (h : si < sj) {e : Fin 11} (hne : e ≠ sj) :
    drop11 sj (syncIdx si sj h e) = e := by
  unfold syncIdx
  rw [dif_neg hne]
  by_cases hlt : e.val < sj.val
  · rw [dif_pos hlt]; unfold drop11; rw [dif_pos hlt]
  · rw [dif_neg hlt]; unfold drop11
    have hne_val : e.val ≠ sj.val := fun hv => hne (Fin.ext hv)
    have hge : ¬(e.val - 1 < sj.val) := by omega
    rw [dif_neg hge]; ext; dsimp; omega

/-- Fast MSB divide-and-conquer Boolean expansion `Fin n → Idx` into a 1024-bit mask. -/
def fexpand : (n : ℕ) → (Fin n → Idx) → ℕ → ℕ
  | 0, _, m => if m.testBit 0 then topBits else 0
  | n + 1, f, m =>
    let lo := fexpand n (fun r => f r.castSucc) m
    let hi := fexpand n (fun r => f r.castSucc) (m >>> (1 <<< n))
    let k := f (Fin.last n)
    (getZ k &&& lo) ||| (getO k &&& hi)

private lemma key_succ_eq (n : ℕ) (z : Fin (n + 1) → Bool) :
    Bundles.Profile.key z =
      Bundles.Profile.key (fun r : Fin n => z r.castSucc) +
      if z (Fin.last n) then 2 ^ n else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hkn : k < n
  · rw [Bundles.Profile.key_bit z ⟨k, by omega⟩]
    cases hz : z (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (Bundles.Profile.key_bit (fun r : Fin n => z r.castSucc) ⟨k, hkn⟩).symm
    · simp only [↓reduceIte]
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hev : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := hev
      have hrhs : (Bundles.Profile.key (fun r : Fin n => z r.castSucc) + 2 ^ n).testBit k =
          (Bundles.Profile.key (fun r : Fin n => z r.castSucc)).testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_comm, hpow, Nat.mul_add_div (by positivity), hc, Nat.mul_add_mod]
      rw [hrhs, Bundles.Profile.key_bit (fun r : Fin n => z r.castSucc) ⟨k, hkn⟩]
      rfl
  · by_cases hkeq : k = n
    · subst hkeq
      rw [Bundles.Profile.key_bit z ⟨k, Nat.lt_succ_self k⟩]
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast]
      have hlt := Bundles.Profile.key_lt (fun r : Fin k => z r.castSucc)
      cases hz : z (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact (Nat.testBit_lt_two_pow hlt).symm
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
          Nat.div_eq_of_lt hlt]
        rfl
    · have hkgt : n + 1 ≤ k := by omega
      have h1 : Bundles.Profile.key z < 2 ^ k :=
        lt_of_lt_of_le (Bundles.Profile.key_lt z) (Nat.pow_le_pow_right (by omega) hkgt)
      have h2 : Bundles.Profile.key (fun r : Fin n => z r.castSucc) +
          (if z (Fin.last n) then 2 ^ n else 0) < 2 ^ k := by
        have hlt := Bundles.Profile.key_lt (fun r : Fin n => z r.castSucc)
        have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
        rw [Nat.pow_succ, Nat.mul_two] at hle
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma read_fexpand : ∀ (n : ℕ) (f : Fin n → Idx) (m : ℕ) (x : X),
    read (fexpand n f m) x = m.testBit (Bundles.Profile.key (x ∘ f))
  | 0, f, m, x => by
    have hk0 : Bundles.Profile.key (x ∘ f) = 0 := by
      have := Bundles.Profile.key_lt (x ∘ f); simp at this; omega
    rw [hk0, fexpand]
    cases hm : m.testBit 0
    · change (0 : ℕ).testBit _ = false; simp
    · simp [read_top]
  | n + 1, f, m, x => by
    simp only [fexpand, read_or, read_and, getZ_eq, getO_eq, read_zero, read_one]
    rw [read_fexpand n, read_fexpand n, key_succ_eq n (x ∘ f)]
    have hsh : (1 : ℕ) <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
    cases hx : x (f (Fin.last n))
    · simp [hx, Function.comp_def]
    · simp [hx, Function.comp_def, Nat.testBit_shiftRight, hsh, Nat.add_comm]

def fexpandL : List Idx → ℕ → ℕ
  | [], m => if m.testBit 0 then topBits else 0
  | [k0], m => fexpand 1 ![k0] m
  | [k0, k1], m => fexpand 2 ![k0, k1] m
  | [k0, k1, k2], m => fexpand 3 ![k0, k1, k2] m
  | [k0, k1, k2, k3], m => fexpand 4 ![k0, k1, k2, k3] m
  | _, _ => 0

lemma fexpandL_eq (ks : List Idx) (hlen : ks.length ≤ 4) (m : ℕ) :
    fexpandL ks m = fexpand ks.length (fun r => ks[r.val]'r.isLt) m := by
  match ks with
  | [] => rfl
  | [k0] => rfl
  | [k0, k1] => rfl
  | [k0, k1, k2] => rfl
  | [k0, k1, k2, k3] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

lemma read_fexpandL (ks : List Idx) (hlen : ks.length ≤ 4) (m : ℕ) (x : X) :
    read (fexpandL ks m) x = m.testBit (Bundles.Profile.key (fun r : Fin ks.length => x (ks[r.val]'r.isLt))) := by
  rw [fexpandL_eq ks hlen m, read_fexpand]; rfl

/-- Pure decidable monotonicity check for an `n`-input gate bitmask `m` (`n ≤ 4`). -/
def risingMask (n m : ℕ) : Bool :=
  (List.range (1 <<< n)).all fun z =>
    if m.testBit z then
      (List.range n).all fun j => m.testBit (z ||| (1 <<< j))
    else true

lemma risingMask_mono {n m : ℕ} (hr : risingMask n m = true) :
    ∀ (x y : Fin n → Bool), x ≤ y → m.testBit (Bundles.Profile.key x) ≤ m.testBit (Bundles.Profile.key y) := by
  have hstep : ∀ (x y : Fin n → Bool), x ≤ y →
      ∀ (k : ℕ), k ≤ n →
        let z : Fin n → Bool := fun i => if i.val < k then y i else x i
        m.testBit (Bundles.Profile.key x) ≤ m.testBit (Bundles.Profile.key z) := by
    intro x y hxy k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hrn
      have hprev := ih (by omega)
      let z0 : Fin n → Bool := fun i => if i.val < r then y i else x i
      let z1 : Fin n → Bool := fun i => if i.val < r + 1 then y i else x i
      change m.testBit (Bundles.Profile.key x) ≤ m.testBit (Bundles.Profile.key z1)
      refine hprev.trans ?_
      change m.testBit (Bundles.Profile.key z0) ≤ m.testBit (Bundles.Profile.key z1)
      by_cases hmz0 : m.testBit (Bundles.Profile.key z0) = true
      · have hlt0 : Bundles.Profile.key z0 < 1 <<< n := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Bundles.Profile.key_lt z0
        by_cases hdiff : z0 ⟨r, by omega⟩ = z1 ⟨r, by omega⟩
        · have hz_eq : z0 = z1 := by
            funext i
            by_cases hir : i.val = r
            · have hi : i = ⟨r, by omega⟩ := Fin.ext hir
              rw [hi]; exact hdiff
            · dsimp only [z0, z1]
              by_cases h1 : i.val < r
              · rw [if_pos h1, if_pos (by omega)]
              · rw [if_neg h1, if_neg (by omega)]
          rw [hz_eq]
        · have hyr : y ⟨r, by omega⟩ = true := by
            have h0 : z0 ⟨r, by omega⟩ = x ⟨r, by omega⟩ := by simp [z0]
            have h1 : z1 ⟨r, by omega⟩ = y ⟨r, by omega⟩ := by simp [z1]
            have hle := hxy ⟨r, by omega⟩
            rw [h0, h1] at hdiff
            cases hx : x ⟨r, by omega⟩ <;> cases hy : y ⟨r, by omega⟩
            · simp_all
            · rfl
            · rw [hx, hy] at hle
              have hntf : ¬(true ≤ false) := by decide
              exact (hntf hle).elim
            · simp_all
          have hkey_or : Bundles.Profile.key z1 = Bundles.Profile.key z0 ||| (1 <<< r) := by
            apply Nat.eq_of_testBit_eq; intro b
            rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hbn : b < n
            · rw [Bundles.Profile.key_bit z1 ⟨b, hbn⟩, Bundles.Profile.key_bit z0 ⟨b, hbn⟩]
              by_cases hbr : b = r
              · subst hbr; simp [z1, hyr]
              · have hne : r ≠ b := Ne.symm hbr
                simp only [hne, decide_false, Bool.or_false]
                dsimp only [z0, z1]
                by_cases h1 : b < r
                · rw [if_pos h1, if_pos (by omega)]
                · rw [if_neg h1, if_neg (by omega)]
            · have hlt1 : Bundles.Profile.key z1 < 2 ^ b :=
                lt_of_lt_of_le (Bundles.Profile.key_lt z1) (Nat.pow_le_pow_right (by omega) (by omega))
              have hlt0' : Bundles.Profile.key z0 < 2 ^ b :=
                lt_of_lt_of_le (Bundles.Profile.key_lt z0) (Nat.pow_le_pow_right (by omega) (by omega))
              have hne : r ≠ b := by omega
              rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt0']
              simp [hne]
          have h1 := List.all_eq_true.mp hr (Bundles.Profile.key z0) (List.mem_range.mpr hlt0)
          rw [if_pos hmz0] at h1
          have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
          rw [hkey_or, h2]; exact Bool.le_true _
      · have h0 : m.testBit (Bundles.Profile.key z0) = false := Bool.eq_false_iff.mpr hmz0
        rw [h0]; exact Bool.false_le _
  intro x y hxy
  have h := hstep x y hxy n (le_refl n)
  have hy_eq : (fun i : Fin n => if i.val < n then y i else x i) = y := by
    funext i; rw [if_pos i.isLt]
  simpa [hy_eq] using h

/-- Precomputed per-`(g, code)` edge incidence context (built ONCE per canonical `code`). -/
structure CodeCtx where
  allF1 : List (Fin 11)
  allF2 : List (Fin 11)
  freeE : Fin 7 → List (Fin 11)
  f1E   : Fin 7 → List (Fin 11)
  f2E   : Fin 7 → List (Fin 11)

def incEdges (g : Fin 22) (v : Fin 7) : List (Fin 11) :=
  (List.finRange 11).filter fun e => (edgeEnds g e).1 == v || (edgeEnds g e).2 == v

def mkCodeCtx (g : Fin 22) (code : ℕ) : CodeCtx :=
  { allF1 := (List.finRange 11).filter fun e => edgeLab code e == 1
    allF2 := (List.finRange 11).filter fun e => edgeLab code e == 2
    freeE := fun v => (incEdges g v).filter fun e => edgeLab code e == 0
    f1E   := fun v => (incEdges g v).filter fun e => edgeLab code e == 1
    f2E   := fun v => (incEdges g v).filter fun e => edgeLab code e == 2 }

def syncStep (ctx : CodeCtx) (mp : Fin 11 → Idx) (m : Fin 7 → ℕ) (v : Fin 7) (p : ℕ × ℕ) : ℕ × ℕ :=
  let core := fexpandL ((ctx.freeE v).map mp) (m v)
  let trH := (ctx.f2E v).foldl (fun acc e => acc ||| getO (mp e)) 0
  let trT := (ctx.f1E v).foldl (fun acc e => acc ||| getZ (mp e)) 0
  (p.1 &&& (trH ||| core), p.2 &&& (trT ||| neg core))

/-- Build the 10-bit synced `(H10, T10)` pair in a single pass (~40 GMP ops total). -/
def syncPair (ctx : CodeCtx) (m : Fin 7 → ℕ) (si sj : Fin 11) (h : si < sj) : ℕ × ℕ :=
  let mp := syncIdx si sj h
  let H0 := ctx.allF1.foldl (fun acc e => acc &&& getO (mp e)) topBits
  let T0 := ctx.allF2.foldl (fun acc e => acc &&& getZ (mp e)) topBits
  syncStep ctx mp m 6 (syncStep ctx mp m 5 (syncStep ctx mp m 4
    (syncStep ctx mp m 3 (syncStep ctx mp m 2 (syncStep ctx mp m 1
      (syncStep ctx mp m 0 (H0, T0)))))))

private lemma read_zero_nat (x : X) : read 0 x = false := by
  change (0 : ℕ).testBit _ = false; simp

private lemma read_foldl_and_O (mp : Fin 11 → Idx) (l : List (Fin 11)) (init : ℕ) (x : X) :
    read (l.foldl (fun acc e => acc &&& getO (mp e)) init) x = true ↔
      read init x = true ∧ ∀ e ∈ l, x (mp e) = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, read_and, getO_eq, read_one, Bool.and_eq_true]
    simp [and_assoc]

private lemma read_foldl_and_Z (mp : Fin 11 → Idx) (l : List (Fin 11)) (init : ℕ) (x : X) :
    read (l.foldl (fun acc e => acc &&& getZ (mp e)) init) x = true ↔
      read init x = true ∧ ∀ e ∈ l, x (mp e) = false := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, read_and, getZ_eq, read_zero, Bool.and_eq_true, Bool.not_eq_true']
    simp [and_assoc]

private lemma read_foldl_or_O (mp : Fin 11 → Idx) (l : List (Fin 11)) (init : ℕ) (x : X) :
    read (l.foldl (fun acc e => acc ||| getO (mp e)) init) x = true ↔
      read init x = true ∨ ∃ e ∈ l, x (mp e) = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, read_or, getO_eq, read_one, Bool.or_eq_true]
    simp [or_assoc]

private lemma read_foldl_or_Z (mp : Fin 11 → Idx) (l : List (Fin 11)) (init : ℕ) (x : X) :
    read (l.foldl (fun acc e => acc ||| getZ (mp e)) init) x = true ↔
      read init x = true ∨ ∃ e ∈ l, x (mp e) = false := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, read_or, getZ_eq, read_zero, Bool.or_eq_true, Bool.not_eq_true']
    simp [or_assoc]

private lemma read_core_eq (ctx : CodeCtx) (mp : Fin 11 → Idx) (m : Fin 7 → ℕ)
    (v : Fin 7) (hlen : (ctx.freeE v).length ≤ 4) (x : X) :
    read (fexpandL ((ctx.freeE v).map mp) (m v)) x =
      (m v).testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
        x (mp ((ctx.freeE v)[r.val]'r.isLt))) := by
  have hlen' : ((ctx.freeE v).map mp).length ≤ 4 := by rw [List.length_map]; exact hlen
  rw [read_fexpandL _ hlen' (m v) x]
  congr 1
  apply Nat.eq_of_testBit_eq; intro k
  have hl : ((ctx.freeE v).map mp).length = (ctx.freeE v).length := List.length_map _
  by_cases hk : k < (ctx.freeE v).length
  · rw [Bundles.Profile.key_bit _ ⟨k, by omega⟩, Bundles.Profile.key_bit _ ⟨k, hk⟩]; simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Bundles.Profile.key_lt _)
          (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Bundles.Profile.key_lt _)
          (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma read_syncStep_1 (ctx : CodeCtx) (mp : Fin 11 → Idx) (m : Fin 7 → ℕ)
    (v : Fin 7) (hlen : (ctx.freeE v).length ≤ 4) (p : ℕ × ℕ) (x : X) :
    read (syncStep ctx mp m v p).1 x = true ↔
      read p.1 x = true ∧
      ((∃ e ∈ ctx.f2E v, x (mp e) = true) ∨
        (m v).testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
          x (mp ((ctx.freeE v)[r.val]'r.isLt))) = true) := by
  unfold syncStep
  rw [read_and, Bool.and_eq_true, read_or, Bool.or_eq_true, read_foldl_or_O,
    read_zero_nat, read_core_eq ctx mp m v hlen x]
  simp

private lemma read_syncStep_2 (ctx : CodeCtx) (mp : Fin 11 → Idx) (m : Fin 7 → ℕ)
    (v : Fin 7) (hlen : (ctx.freeE v).length ≤ 4) (p : ℕ × ℕ) (x : X) :
    read (syncStep ctx mp m v p).2 x = true ↔
      read p.2 x = true ∧
      ((∃ e ∈ ctx.f1E v, x (mp e) = false) ∨
        (m v).testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
          x (mp ((ctx.freeE v)[r.val]'r.isLt))) = false) := by
  unfold syncStep
  rw [read_and, Bool.and_eq_true, read_or, Bool.or_eq_true, read_foldl_or_Z,
    read_zero_nat, read_neg, Bool.not_eq_true', read_core_eq ctx mp m v hlen x]
  simp

lemma read_syncPair_H (g : Fin 22) (code : ℕ) (m : Fin 7 → ℕ)
    (hfree : ∀ v : Fin 7, ((mkCodeCtx g code).freeE v).length ≤ 4)
    (si sj : Fin 11) (h : si < sj) (x : X) :
    read (syncPair (mkCodeCtx g code) m si sj h).1 x = true ↔
      (∀ e : Fin 11, edgeLab code e = 1 → x (syncIdx si sj h e) = true) ∧
      ∀ v : Fin 7,
        (∃ e ∈ (mkCodeCtx g code).f2E v, x (syncIdx si sj h e) = true) ∨
        (m v).testBit (Bundles.Profile.key fun r : Fin ((mkCodeCtx g code).freeE v).length =>
          x (syncIdx si sj h (((mkCodeCtx g code).freeE v)[r.val]'r.isLt))) = true := by
  set ctx := mkCodeCtx g code
  set mp := syncIdx si sj h
  unfold syncPair
  dsimp only
  rw [read_syncStep_1 ctx mp m 6 (hfree 6), read_syncStep_1 ctx mp m 5 (hfree 5),
      read_syncStep_1 ctx mp m 4 (hfree 4), read_syncStep_1 ctx mp m 3 (hfree 3),
      read_syncStep_1 ctx mp m 2 (hfree 2), read_syncStep_1 ctx mp m 1 (hfree 1),
      read_syncStep_1 ctx mp m 0 (hfree 0), read_foldl_and_O, read_top]
  have hall1 : (∀ e ∈ ctx.allF1, x (syncIdx si sj h e) = true) ↔
      (∀ e : Fin 11, edgeLab code e = 1 → x (syncIdx si sj h e) = true) := by
    simp [ctx, mkCodeCtx, List.mem_filter, List.mem_finRange]
  simp only [true_and]
  rw [hall1]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hf1, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩
    refine ⟨hf1, fun v => ?_⟩
    fin_cases v <;> first | exact hv0 | exact hv1 | exact hv2 | exact hv3 | exact hv4 | exact hv5 | exact hv6
  · rintro ⟨hf1, hv⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hf1, hv 0⟩, hv 1⟩, hv 2⟩, hv 3⟩, hv 4⟩, hv 5⟩, hv 6⟩

lemma read_syncPair_T (g : Fin 22) (code : ℕ) (m : Fin 7 → ℕ)
    (hfree : ∀ v : Fin 7, ((mkCodeCtx g code).freeE v).length ≤ 4)
    (si sj : Fin 11) (h : si < sj) (x : X) :
    read (syncPair (mkCodeCtx g code) m si sj h).2 x = true ↔
      (∀ e : Fin 11, edgeLab code e = 2 → x (syncIdx si sj h e) = false) ∧
      ∀ v : Fin 7,
        (∃ e ∈ (mkCodeCtx g code).f1E v, x (syncIdx si sj h e) = false) ∨
        (m v).testBit (Bundles.Profile.key fun r : Fin ((mkCodeCtx g code).freeE v).length =>
          x (syncIdx si sj h (((mkCodeCtx g code).freeE v)[r.val]'r.isLt))) = false := by
  set ctx := mkCodeCtx g code
  set mp := syncIdx si sj h
  unfold syncPair
  dsimp only
  rw [read_syncStep_2 ctx mp m 6 (hfree 6), read_syncStep_2 ctx mp m 5 (hfree 5),
      read_syncStep_2 ctx mp m 4 (hfree 4), read_syncStep_2 ctx mp m 3 (hfree 3),
      read_syncStep_2 ctx mp m 2 (hfree 2), read_syncStep_2 ctx mp m 1 (hfree 1),
      read_syncStep_2 ctx mp m 0 (hfree 0), read_foldl_and_Z, read_top]
  have hall2 : (∀ e ∈ ctx.allF2, x (syncIdx si sj h e) = false) ↔
      (∀ e : Fin 11, edgeLab code e = 2 → x (syncIdx si sj h e) = false) := by
    simp [ctx, mkCodeCtx, List.mem_filter, List.mem_finRange]
  simp only [true_and]
  rw [hall2]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hf2, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩
    refine ⟨hf2, fun v => ?_⟩
    fin_cases v <;> first | exact hv0 | exact hv1 | exact hv2 | exact hv3 | exact hv4 | exact hv5 | exact hv6
  · rintro ⟨hf2, hv⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hf2, hv 0⟩, hv 1⟩, hv 2⟩, hv 3⟩, hv 4⟩, hv 5⟩, hv 6⟩

lemma syncH10_mono (g : Fin 22) (code : ℕ) (m : Fin 7 → ℕ)
    (hfree : ∀ v : Fin 7, ((mkCodeCtx g code).freeE v).length ≤ 4)
    (hm : ∀ v : Fin 7, risingMask ((mkCodeCtx g code).freeE v).length (m v) = true)
    (si sj : Fin 11) (h : si < sj) :
    Monotone (read (syncPair (mkCodeCtx g code) m si sj h).1) := by
  intro x y hxy
  cases hx : read (syncPair (mkCodeCtx g code) m si sj h).1 x
  · exact Bool.false_le _
  · rw [read_syncPair_H g code m hfree] at hx
    suffices read (syncPair (mkCodeCtx g code) m si sj h).1 y = true by rw [this]
    rw [read_syncPair_H g code m hfree]
    refine ⟨fun e he => le_antisymm (Bool.le_true _) ((hx.1 e he).ge.trans (hxy _)), fun v => ?_⟩
    rcases hx.2 v with ⟨e, he, hxe⟩ | hcore
    · exact .inl ⟨e, he, le_antisymm (Bool.le_true _) (hxe.ge.trans (hxy _))⟩
    · refine .inr ?_
      have hm' := risingMask_mono (hm v)
        (fun r => x (syncIdx si sj h (((mkCodeCtx g code).freeE v)[r.val]'r.isLt)))
        (fun r => y (syncIdx si sj h (((mkCodeCtx g code).freeE v)[r.val]'r.isLt)))
        (fun r => hxy _)
      exact le_antisymm (Bool.le_true _) (hcore.ge.trans hm')

/-! ## 4. Unified `ElevenSpec` with `flip : Bool` & All 4 Refutation Engines -/

noncomputable section

def flipI (x : I) : I :=
  ⟨1 - (x : ℝ), sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩

lemma prob_flipI (x : I) (b : Bool) : prob (flipI x) (!b) = prob x b := by
  cases b <;> simp [prob, flipI]

def edgeAxis {p : Bias} {g : Fin 22} (F : Frame11 p g) (e : Fin 11) : Axis :=
  spoke (F.v (edgeEnds g e).1) (F.v (edgeEnds g e).2)

lemma edgeAxis_live {p : Bias} {g : Fin 22} (F : Frame11 p g) (e : Fin 11) :
    edgeAxis F e ∈ live p := by
  have hlt := edgeEnds_lt g e
  have hbit := edgeEnds_bit g e
  exact ((F.link _ _ hlt).mpr hbit).2

lemma edgeAxis_inj {p : Bias} {g : Fin 22} (F : Frame11 p g) :
    Function.Injective (edgeAxis F) := by
  intro e1 e2 heq
  have hlt1 := edgeEnds_lt g e1
  have hlt2 := edgeEnds_lt g e2
  have hne1 : F.v (edgeEnds g e1).1 ≠ F.v (edgeEnds g e1).2 := F.bij.1.ne hlt1.ne
  have hne2 : F.v (edgeEnds g e2).1 ≠ F.v (edgeEnds g e2).2 := F.bij.1.ne hlt2.ne
  have hset : ({F.v (edgeEnds g e1).1, F.v (edgeEnds g e1).2} : Finset Player) =
      {F.v (edgeEnds g e2).1, F.v (edgeEnds g e2).2} := by
    have hval := congrArg Subtype.val heq
    simpa [edgeAxis, spoke, hne1, hne2] using hval
  have hmem1 : F.v (edgeEnds g e1).1 ∈ ({F.v (edgeEnds g e2).1, F.v (edgeEnds g e2).2} : Finset Player) := by
    rw [← hset]; simp
  have hmem2 : F.v (edgeEnds g e1).2 ∈ ({F.v (edgeEnds g e2).1, F.v (edgeEnds g e2).2} : Finset Player) := by
    rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
  · exact (hlt1.ne (F.bij.1 (h1.trans h2.symm))).elim
  · exact edgeEnds_inj g (Prod.ext (F.bij.1 h1) (F.bij.1 h2))
  · have ha : (edgeEnds g e1).1 = (edgeEnds g e2).2 := F.bij.1 h1
    have hb : (edgeEnds g e1).2 = (edgeEnds g e2).1 := F.bij.1 h2
    exact (lt_asymm (ha ▸ hb ▸ hlt1) hlt2).elim
  · exact (hlt1.ne (F.bij.1 (h1.trans h2.symm))).elim

def qEff (flip : Bool) {p : Bias} {g : Fin 22} (F : Frame11 p g) (e : Fin 11) : I :=
  if flip then flipI (p (edgeAxis F e)) else p (edgeAxis F e)

structure ElevenSpec (p : Bias) (t : Tab) (w : ℝ) (g : Fin 22) (code : ℕ) (m : Fin 7 → ℕ) (flip : Bool) where
  ht : Least p t (value 7) w
  F : Frame11 p g
  hfree : ∀ v : Fin 7, ((mkCodeCtx g code).freeE v).length ≤ 4
  hmono : ∀ v : Fin 7, risingMask ((mkCodeCtx g code).freeE v).length (m v) = true
  hH : ∀ x : Roll, Wins t p (!flip) x →
    ∀ si sj : Fin 11, (h : si < sj) →
      x (edgeAxis F si) = x (edgeAxis F sj) →
      read (syncPair (mkCodeCtx g code) m si sj h).1
        (fun k => Bool.xor flip (x (edgeAxis F (drop11 sj k)))) = true
  hT : ∀ x : Roll, Wins t p flip x →
    ∀ si sj : Fin 11, (h : si < sj) →
      x (edgeAxis F si) = x (edgeAxis F sj) →
      read (syncPair (mkCodeCtx g code) m si sj h).2
        (fun k => Bool.xor flip (x (edgeAxis F (drop11 sj k)))) = true

private lemma avg_flip_eq (flip : Bool) (q : Idx → I) (M : ℕ) :
    Bundles.avg q (fun x => Bundles.ind (read M (fun k => Bool.xor flip (x k)))) =
      Bundles.avg (fun k => if flip then flipI (q k) else q k) (Bundles.ind ∘ read M) := by
  unfold Bundles.avg
  let e : X ≃ X :=
    { toFun := fun x k => Bool.xor flip (x k)
      invFun := fun x k => Bool.xor flip (x k)
      left_inv := fun x => funext fun k => by dsimp only; cases flip <;> cases x k <;> rfl
      right_inv := fun x => funext fun k => by dsimp only; cases flip <;> cases x k <;> rfl }
  refine Finset.sum_equiv e (fun _ => by simp) fun x _ => ?_
  simp only [Function.comp_apply, Bundles.mass, e, Equiv.coe_fn_mk]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  cases flip
  · simp
  · simp [prob_flipI]

/-- Core synchronization inequality: for any `si < sj`, there exists a 10-die bias vector `q10`
matching `qEff` off `{si, sj}` with BOTH `value 7 < avg q10 H10` and `value 7 < avg q10 T10`. -/
theorem ElevenSpec.sync_pair {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {si sj : Fin 11} (h : si < sj) :
    ∃ q10 : Idx → I,
      (∀ k : Idx, drop11 sj k ≠ si → q10 k = qEff flip S.F (drop11 sj k)) ∧
      value 7 < Bundles.avg q10 (Bundles.ind ∘ read (syncPair (mkCodeCtx g code) m si sj h).1) ∧
      value 7 < Bundles.avg q10 (Bundles.ind ∘ read (syncPair (mkCodeCtx g code) m si sj h).2) := by
  obtain ⟨a, hb⟩ := Sync.both S.ht (edgeAxis_live S.F si) (edgeAxis_live S.F sj)
    ((edgeAxis_inj S.F).ne h.ne)
  let p1 : Bias := Function.update p (edgeAxis S.F si) a
  let e10 : Idx → Axis := fun k => edgeAxis S.F (drop11 sj k)
  have he10_inj : Function.Injective e10 := (edgeAxis_inj S.F).comp (drop11_inj sj)
  let q10 : Idx → I := fun k => if flip then flipI (p1 (e10 k)) else p1 (e10 k)
  have hmatch (k : Idx) (hne : drop11 sj k ≠ si) : q10 k = qEff flip S.F (drop11 sj k) := by
    have hax : e10 k ≠ edgeAxis S.F si := (edgeAxis_inj S.F).ne hne
    simp [q10, qEff, p1, e10, hax]
  have hbound_side (M : ℕ) (b : Bool)
      (hwinM : ∀ x : Roll, Wins t p b x →
        x (edgeAxis S.F si) = x (edgeAxis S.F sj) →
        read M (fun k => Bool.xor flip (x (e10 k))) = true) :
      avg p1 (Sync.restricted p t (edgeAxis S.F si) (edgeAxis S.F sj) b) ≤
        Bundles.avg q10 (Bundles.ind ∘ read M) := by
    change avg p1 _ ≤ Bundles.avg (fun k => if flip then flipI ((p1 ∘ e10) k) else (p1 ∘ e10) k) (Bundles.ind ∘ read M)
    rw [← avg_flip_eq flip (p1 ∘ e10) M, ← Bundles.image_average e10 he10_inj p1]
    apply Bundles.bound p1 (Sync.at_most _ _ _ _ _)
    · intro z; simp only [Function.comp_apply, Bundles.ind]; split_ifs <;> norm_num
    · intro z _ hz
      have hwin : Wins t p b (Sync.join (edgeAxis S.F si) (edgeAxis S.F sj) z) := Sync.hit.mp hz
      have heq_diag : Sync.join (edgeAxis S.F si) (edgeAxis S.F sj) z (edgeAxis S.F si) =
          Sync.join (edgeAxis S.F si) (edgeAxis S.F sj) z (edgeAxis S.F sj) := by
        simp [Sync.join, (edgeAxis_inj S.F).ne h.ne]
      have hcoord : (fun k => Bool.xor flip (Sync.join (edgeAxis S.F si) (edgeAxis S.F sj) z (e10 k))) =
          (fun k => Bool.xor flip (z (e10 k))) := by
        funext k
        have hne : e10 k ≠ edgeAxis S.F sj := (edgeAxis_inj S.F).ne (drop11_ne sj k)
        simp [Sync.join, hne]
      have hM := hwinM _ hwin heq_diag
      rw [hcoord] at hM
      simp only [Function.comp_apply, hM, Bundles.ind, ↓reduceIte]
  refine ⟨q10, hmatch, ?_, ?_⟩
  · exact (hb (!flip)).trans_le (hbound_side _ (!flip) fun x hx heq => S.hH x hx si sj h heq)
  · exact (hb flip).trans_le (hbound_side _ flip fun x hx heq => S.hT x hx si sj h heq)

/-- Refutation engine 1: 7-player `Proof7` (handles all 67,436 `d0` + `d1` + `mord` tables). -/
theorem ElevenSpec.proof7_false {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {si sj : Fin 11} (h : si < sj) {P : Proof7}
    (hver : verify7 P (syncPair (mkCodeCtx g code) m si sj h).1
      (syncPair (mkCodeCtx g code) m si sj h).2 = true) : False := by
  obtain ⟨q10, _, hH, hT⟩ := S.sync_pair h
  have hmono := syncH10_mono g code m S.hfree S.hmono si sj h
  obtain ⟨q', u', hrunH, hrunT⟩ := Bundles.Ordered.run (sound7 hver hmono) q10
  have h1 : value 7 < headPoly q' u' := by
    simpa [SignedPair.col, SignedPair.unanimous, headPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hH.trans_le hrunH
  have h2 : value 7 < tailPoly q' u' := by
    simpa [SignedPair.col, SignedPair.unanimous, tailPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hT.trans_le hrunT
  exact (lt_min h1 h2).not_ge ((value_attained 7).2 ⟨(q', u'), rfl⟩)

/-- Refutation engine 2: certified strict bias ordering `qEff U < qEff L` via `MaskOrder`. -/
theorem ElevenSpec.order_lt {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {si sj U L : Fin 11} (h : si < sj)
    (hUsi : U ≠ si) (hUsj : U ≠ sj) (hLsi : L ≠ si) (hLsj : L ≠ sj)
    {h1 t1 : Bool} {P : Proof7}
    (hver : verify7 P
      (fopt (syncIdx si sj h U) (syncIdx si sj h L) h1 (syncPair (mkCodeCtx g code) m si sj h).1)
      (fopt (syncIdx si sj h U) (syncIdx si sj h L) t1 (syncPair (mkCodeCtx g code) m si sj h).2) = true) :
    (qEff flip S.F U : ℝ) < (qEff flip S.F L : ℝ) := by
  by_contra! hle
  obtain ⟨q10, hmatch, hH, hT⟩ := S.sync_pair h
  set u := syncIdx si sj h U
  set l := syncIdx si sj h L
  have hdu : drop11 sj u = U := drop11_syncIdx_of_ne si sj h hUsj
  have hdl : drop11 sj l = L := drop11_syncIdx_of_ne si sj h hLsj
  have hqu : q10 u = qEff flip S.F U := by
    have := hmatch u (by rw [hdu]; exact hUsi); rwa [hdu] at this
  have hql : q10 l = qEff flip S.F L := by
    have := hmatch l (by rw [hdl]; exact hLsi); rwa [hdl] at this
  have hqle : (q10 l : ℝ) ≤ (q10 u : ℝ) := by rwa [hqu, hql]
  rw [fopt_eq, fopt_eq] at hver
  have hmono := option_mono u l h1 (syncH10_mono g code m S.hfree S.hmono si sj h)
  have hH' : value 7 < Bundles.avg q10 (Bundles.ind ∘ read (option u l h1 _)) :=
    hH.trans_le (Bundles.moves_le hqle (option_moves u l h1 _))
  have hT' : value 7 < Bundles.avg q10 (Bundles.ind ∘ read (option u l t1 _)) :=
    hT.trans_le (Bundles.moves_le hqle (option_moves u l t1 _))
  obtain ⟨q', u', hrunH, hrunT⟩ := Bundles.Ordered.run (sound7 hver hmono) q10
  have h1' : value 7 < headPoly q' u' := by
    simpa [SignedPair.col, SignedPair.unanimous, headPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hH'.trans_le hrunH
  have h2' : value 7 < tailPoly q' u' := by
    simpa [SignedPair.col, SignedPair.unanimous, tailPoly,
      BinaryReduction.Rigidity.avg, BinaryReduction.face] using hT'.trans_le hrunT
  exact (lt_min h1' h2').not_ge ((value_attained 7).2 ⟨(q', u'), rfl⟩)

/-- Refutation engine 3: certified 10D SWAR Bernstein + SOS contradiction (handles all 12 analytic cases). -/
theorem ElevenSpec.swar_false {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {si sj : Fin 11} (h : si < sj)
    {ords : List (Idx × Idx)} {tips : List (Idx × Idx × Bool)} {tr : SWARTree}
    (hswar : checkSWAR (syncPair (mkCodeCtx g code) m si sj h).1
      (syncPair (mkCodeCtx g code) m si sj h).2 ords tips tr = true)
    (hords : ∀ pr ∈ ords, drop11 sj pr.1 ≠ si ∧ drop11 sj pr.2 ≠ si ∧
      (qEff flip S.F (drop11 sj pr.1) : ℝ) ≤ (qEff flip S.F (drop11 sj pr.2) : ℝ))
    (htips : ∀ tp ∈ tips, drop11 sj tp.1 ≠ si ∧ drop11 sj tp.2.1 ≠ si ∧
      TipCond (fun k => (qEff flip S.F (drop11 sj k) : ℝ)) tp.1 tp.2.1 tp.2.2) : False := by
  obtain ⟨q10, hmatch, hH, hT⟩ := S.sync_pair h
  have hvpos : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have hprod_gt : (value 7) ^ 2 <
      Bundles.avg q10 (Bundles.ind ∘ read (syncPair (mkCodeCtx g code) m si sj h).1) *
      Bundles.avg q10 (Bundles.ind ∘ read (syncPair (mkCodeCtx g code) m si sj h).2) := by
    rw [sq]; exact mul_lt_mul'' hH hT hvpos.le hvpos.le
  have hords' : ∀ pr ∈ ords, (q10 pr.1 : ℝ) ≤ (q10 pr.2 : ℝ) := fun pr hpr => by
    obtain ⟨h1, h2, hle⟩ := hords pr hpr
    rw [hmatch pr.1 h1, hmatch pr.2 h2]; exact hle
  have htips' : ∀ tp ∈ tips, TipCond (fun k => (q10 k : ℝ)) tp.1 tp.2.1 tp.2.2 := fun tp htp => by
    obtain ⟨h1, h2, ht⟩ := htips tp htp
    unfold TipCond at ht ⊢
    dsimp only at ht ⊢
    rw [hmatch tp.1 h1, hmatch tp.2.1 h2]; exact ht
  have hprod_lt := swar_bound hswar q10 hords' htips'
  linarith

end

/-! ## 5. Compact Batch Certificate Format & Generic Soundness for All 67,493 Tables -/

structure OrdStep where
  si : Fin 11
  sj : Fin 11
  u  : Fin 11
  l  : Fin 11
  h1 : Bool
  t1 : Bool
  P  : Proof7

def checkOrdStep (ctx : CodeCtx) (m : Fin 7 → ℕ) (st : OrdStep) : Bool :=
  if h : st.si < st.sj then
    st.u != st.si && st.u != st.sj && st.l != st.si && st.l != st.sj &&
    let pair := syncPair ctx m st.si st.sj h
    let ui := syncIdx st.si st.sj h st.u
    let li := syncIdx st.si st.sj h st.l
    verify7 st.P (fopt ui li st.h1 pair.1) (fopt ui li st.t1 pair.2)
  else false

def checkCycleSteps (ctx : CodeCtx) (m : Fin 7 → ℕ) : List OrdStep → Bool
  | [] => false
  | st0 :: rest =>
    let rec go (prevL : Fin 11) : List OrdStep → Bool
      | [] => prevL == st0.u
      | st :: tl => (st.u == prevL) && checkOrdStep ctx m st && go st.l tl
    checkOrdStep ctx m st0 && go st0.l rest

inductive TableCert where
  | wire (si sj : Fin 11) (c0 c1 c2 c3 c4 c5 c6 : ℕ)
  | proof (si sj : Fin 11) (P : Proof7)
  | cycle (steps : List OrdStep)
  | analytic (id : ℕ)

def checkTableCert (ctx : CodeCtx) (m : Fin 7 → ℕ) : TableCert → Bool
  | .wire si sj c0 c1 c2 c3 c4 c5 c6 =>
    if h : si < sj then
      let pair := syncPair ctx m si sj h
      fvalid7 c0 c1 c2 c3 c4 c5 c6 pair.1 pair.2
    else false
  | .proof si sj P =>
    if h : si < sj then
      let pair := syncPair ctx m si sj h
      verify7 P pair.1 pair.2
    else false
  | .cycle steps => checkCycleSteps ctx m steps
  | .analytic _ => false

noncomputable section

theorem checkOrdStep_sound {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {st : OrdStep} (h : checkOrdStep (mkCodeCtx g code) m st = true) :
    (qEff flip S.F st.u : ℝ) < (qEff flip S.F st.l : ℝ) := by
  by_cases hlt : st.si < st.sj
  · simp only [checkOrdStep, dif_pos hlt, Bool.and_eq_true, bne_iff_ne] at h
    exact S.order_lt hlt h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  · simp only [checkOrdStep, dif_neg hlt] at h
    exact (Bool.false_ne_true h).elim

theorem checkCycleSteps_sound {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {steps : List OrdStep} (h : checkCycleSteps (mkCodeCtx g code) m steps = true) : False := by
  cases steps with
  | nil =>
    simp only [checkCycleSteps] at h
    exact Bool.false_ne_true h
  | cons st0 rest =>
    unfold checkCycleSteps at h
    simp only [Bool.and_eq_true] at h
    have h0 := checkOrdStep_sound S h.1
    have hgo : ∀ (prevL : Fin 11) (l : List OrdStep),
        (qEff flip S.F st0.u : ℝ) < (qEff flip S.F prevL : ℝ) →
        checkCycleSteps.go (mkCodeCtx g code) m st0 prevL l = true → False := by
      intro prevL l
      induction l generalizing prevL with
      | nil =>
        intro hlt hchk
        simp only [checkCycleSteps.go, beq_iff_eq] at hchk
        rw [hchk] at hlt; exact lt_irrefl _ hlt
      | cons st tl ih =>
        intro hlt hchk
        simp only [checkCycleSteps.go, Bool.and_eq_true, beq_iff_eq] at hchk
        have hst := checkOrdStep_sound S hchk.1.2
        rw [hchk.1.1] at hst
        exact ih st.l (hlt.trans hst) hchk.2
    exact hgo st0.l rest h0 h.2

theorem checkTableCert_sound {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} (S : ElevenSpec p t w g code m flip)
    {cert : TableCert} (h : checkTableCert (mkCodeCtx g code) m cert = true) : False := by
  cases cert with
  | wire si sj c0 c1 c2 c3 c4 c5 c6 =>
    by_cases hlt : si < sj
    · simp only [checkTableCert, dif_pos hlt] at h
      exact S.proof7_false hlt (P := .wire c0 c1 c2 c3 c4 c5 c6) h
    · simp only [checkTableCert, dif_neg hlt] at h
      exact Bool.false_ne_true h
  | proof si sj P =>
    by_cases hlt : si < sj
    · simp only [checkTableCert, dif_pos hlt] at h
      exact S.proof7_false hlt h
    · simp only [checkTableCert, dif_neg hlt] at h
      exact Bool.false_ne_true h
  | cycle steps =>
    exact checkCycleSteps_sound S h
  | analytic _ =>
    simp only [checkTableCert] at h
    exact Bool.false_ne_true h

end

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenMask
