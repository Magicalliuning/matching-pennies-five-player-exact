import ElevenGraph

/-! # Pure-Kernel 10D Base-3 Bitwise SWAR Bernstein + Certified SOS Engine

Verifies upper bounds `avg q H * avg q T ≤ 81049 / 2^24 < (value 7)^2` on the
10-dimensional unit cube `[0, 1]^10` subject to order-cone inequalities `q u ≤ q l`
and `TipPair.interval` bounds, using 32-bit SWAR lanes (`3^10 = 59049` lanes packed
into a single `ℕ`), fixed-scale ceiling de Casteljau bisection (`S = 2^24`), and
witness-free parallel bitwise `(1 - 2 t_k)^2` SOS reduction. Pure kernel `rfl`,
zero `native_decide`, zero custom axioms. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob)
open Bundles.Masks (Idx X read)

/-! ## 1. Executable 10D Base-3 SWAR Engine (`W = 32`, `S = 2^24`) -/

def W : ℕ := 32
def SCALE : ℕ := 1 <<< 24
def THRESH : ℕ := 81049
def BIAS : ℕ := 1 <<< 28
def N3 : ℕ := 59049

def pow3 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 3 * pow3 n

def rep3 (x s : ℕ) : ℕ := x + (x <<< s) + (x <<< (2 * s))

def buildAllLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, step, acc => buildAllLoop n (3 * step) (rep3 acc step)

def buildAll (v : ℕ) : ℕ := buildAllLoop 10 W v

def buildDig0Loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | n + 1, i, k, step, acc =>
    let acc' := if i == k then acc else rep3 acc step
    buildDig0Loop n (i + 1) k (3 * step) acc'

def buildDig0 (k v : ℕ) : ℕ := buildDig0Loop 10 0 k W v

def ALL_BIT28 : ℕ := buildAll (1 <<< 28)
def ALL_TOP4  : ℕ := buildAll (0xF <<< 28)
def ALL_TOP3  : ℕ := buildAll (0x7 <<< 29)
def ALL_BT    : ℕ := buildAll (BIAS + THRESH)

structure AxisMasks where
  s       : ℕ
  m0      : ℕ
  m1      : ℕ
  m2      : ℕ
  one0    : ℕ
  three0  : ℕ
  val0    : ℕ
  bias0   : ℕ
  bit31_0 : ℕ
  lo31_0  : ℕ
  safe0   : ℕ

def mkAxis (k : ℕ) : AxisMasks :=
  let s := W * pow3 k
  let m0 := buildDig0 k ((1 <<< 32) - 1)
  { s := s
    m0 := m0
    m1 := m0 <<< s
    m2 := m0 <<< (2 * s)
    one0 := buildDig0 k 1
    three0 := buildDig0 k 3
    val0 := buildDig0 k ((1 <<< 28) - 1)
    bias0 := buildDig0 k (1 <<< 28)
    bit31_0 := buildDig0 k (1 <<< 31)
    lo31_0 := buildDig0 k ((1 <<< 31) - 1)
    safe0 := buildDig0 k ((1 <<< 28) - 1) }

def AX0 : AxisMasks := mkAxis 0
def AX1 : AxisMasks := mkAxis 1
def AX2 : AxisMasks := mkAxis 2
def AX3 : AxisMasks := mkAxis 3
def AX4 : AxisMasks := mkAxis 4
def AX5 : AxisMasks := mkAxis 5
def AX6 : AxisMasks := mkAxis 6
def AX7 : AxisMasks := mkAxis 7
def AX8 : AxisMasks := mkAxis 8
def AX9 : AxisMasks := mkAxis 9

def getAx (k : ℕ) : AxisMasks :=
  match k with
  | 0 => AX0 | 1 => AX1 | 2 => AX2 | 3 => AX3 | 4 => AX4
  | 5 => AX5 | 6 => AX6 | 7 => AX7 | 8 => AX8 | _ => AX9

/-- Exact divide-and-conquer Bernstein initialization `mulMask n H T` on `n` bits. -/
def mulMask : ℕ → ℕ → ℕ → ℕ
  | 0, H, T => if (H &&& 1 == 1) && (T &&& 1 == 1) then SCALE else 0
  | n + 1, H, T =>
    if H == 0 || T == 0 then 0
    else
      let half := 1 <<< n
      let loMask := (1 <<< half) - 1
      let H0 := H &&& loMask
      let H1 := H >>> half
      let T0 := T &&& loMask
      let T1 := T >>> half
      let P0 := mulMask n H0 T0
      let P1 := (mulMask n H0 T1 + mulMask n H1 T0) >>> 1
      let P2 := mulMask n H1 T1
      let s := W * pow3 n
      P0 + (P1 <<< s) + (P2 <<< (2 * s))

/-- Fixed-scale ceiling de Casteljau bisection along axis `ax`. -/
def splitHalf (ax : AxisMasks) (right : Bool) (P : ℕ) : ℕ :=
  let b0 := P &&& ax.m0
  let b1 := (P &&& ax.m1) >>> ax.s
  let b2 := (P &&& ax.m2) >>> (2 * ax.s)
  let m012 := ((b0 + (b1 <<< 1) + b2 + ax.three0) >>> 2) &&& ax.val0
  if right then
    let m12 := ((b1 + b2 + ax.one0) >>> 1) &&& ax.val0
    m012 + (m12 <<< ax.s) + (b2 <<< (2 * ax.s))
  else
    let m01 := ((b0 + b1 + ax.one0) >>> 1) &&& ax.val0
    b0 + (m01 <<< ax.s) + (m012 <<< (2 * ax.s))

def swarSubClamp (ax : AxisMasks) (A B : ℕ) : ℕ :=
  let diff := (A ||| ax.bit31_0) - B
  let ge := (diff &&& ax.bit31_0) >>> 31
  let mask := (ge <<< 31) - ge
  (diff &&& ax.lo31_0) &&& mask

def swarMin (ax : AxisMasks) (A B : ℕ) : ℕ :=
  A - swarSubClamp ax A B

/-- Witness-free parallel bitwise `(1 - 2 t_k)^2` SOS pass with exact equality guard. -/
def sosAxis (ax : AxisMasks) (D : ℕ) : ℕ :=
  let d0 := D &&& ax.m0
  let d1 := (D &&& ax.m1) >>> ax.s
  let d2 := (D &&& ax.m2) >>> (2 * ax.s)
  let pos0 := swarSubClamp ax d0 ax.bias0
  let pos2 := swarSubClamp ax d2 ax.bias0
  let neg1 := swarSubClamp ax ax.bias0 d1
  let lam := swarMin ax neg1 (swarMin ax pos0 pos2) &&& ax.safe0
  let dplus := D + (lam <<< ax.s)
  let sub := lam + (lam <<< (2 * ax.s))
  let dnew := dplus - sub
  if (dnew &&& ALL_TOP3) == 0 && (dnew + sub == dplus) then dnew else D

def sosApply (mask D : ℕ) : ℕ :=
  let D := if mask.testBit 0 then sosAxis AX0 D else D
  let D := if mask.testBit 1 then sosAxis AX1 D else D
  let D := if mask.testBit 2 then sosAxis AX2 D else D
  let D := if mask.testBit 3 then sosAxis AX3 D else D
  let D := if mask.testBit 4 then sosAxis AX4 D else D
  let D := if mask.testBit 5 then sosAxis AX5 D else D
  let D := if mask.testBit 6 then sosAxis AX6 D else D
  let D := if mask.testBit 7 then sosAxis AX7 D else D
  let D := if mask.testBit 8 then sosAxis AX8 D else D
  if mask.testBit 9 then sosAxis AX9 D else D

def leafCheck (sosMask P : ℕ) : Bool :=
  let D := sosApply sosMask (ALL_BT - P)
  (D &&& ALL_TOP4) == ALL_BIT28

/-! ## 2. Dyadic Box Tree Checker -/

abbrev DBox := Fin 10 → ℕ × ℕ

def rootBox : DBox := fun _ => (0, 0)

def boxHalf (B : DBox) (k : Idx) (right : Bool) : DBox :=
  fun i => if i = k then (2 * (B k).1 + (if right then 1 else 0), (B k).2 + 1) else B i

def ordDead (B : DBox) (u l : Idx) : Bool :=
  ((B l).1 + 1) <<< (B u).2 ≤ (B u).1 <<< (B l).2

def tipDead (B : DBox) (i0 i1 : Idx) (isF1 : Bool) : Bool :=
  let a0 := (B i0).1; let d0 := 1 <<< (B i0).2
  let a1 := (B i1).1; let d1 := 1 <<< (B i1).2
  if isF1 then
    (a0 + 1) * 1000 ≤ 319 * d0 ||
    (a1 + 1) * 1000 ≤ 319 * d1 ||
    (a0 + 1) * (a1 + 1) * 1000 ≤ 209 * d0 * d1 ||
    821 * d0 * d1 ≤ a0 * a1 * 1000
  else
    let rlo0 := d0 - (a0 + 1); let rhi0 := d0 - a0
    let rlo1 := d1 - (a1 + 1); let rhi1 := d1 - a1
    rhi0 * 1000 ≤ 319 * d0 ||
    rhi1 * 1000 ≤ 319 * d1 ||
    rhi0 * rhi1 * 1000 ≤ 209 * d0 * d1 ||
    821 * d0 * d1 ≤ rlo0 * rlo1 * 1000

inductive SWARTree where
  | leaf (sosMask : ℕ)
  | pruneOrd (u l : Idx)
  | pruneTip (i0 i1 : Idx) (isF1 : Bool)
  | split (k : Idx) (left right : SWARTree)

def hasOrd (ords : List (Idx × Idx)) (u l : Idx) : Bool :=
  ords.any fun p => p.1 == u && p.2 == l

def hasTip (tips : List (Idx × Idx × Bool)) (i0 i1 : Idx) (isF1 : Bool) : Bool :=
  tips.any fun p => p.1 == i0 && p.2.1 == i1 && p.2.2 == isF1

def checkTree (ords : List (Idx × Idx)) (tips : List (Idx × Idx × Bool)) :
    DBox → ℕ → SWARTree → Bool
  | _, P, .leaf sosMask => leafCheck sosMask P
  | B, _, .pruneOrd u l => hasOrd ords u l && ordDead B u l
  | B, _, .pruneTip i0 i1 f => hasTip tips i0 i1 f && tipDead B i0 i1 f
  | B, P, .split k left right =>
    let BL := boxHalf B k false
    let BR := boxHalf B k true
    let okL := match left with
      | .pruneOrd u l => hasOrd ords u l && ordDead BL u l
      | .pruneTip i0 i1 f => hasTip tips i0 i1 f && tipDead BL i0 i1 f
      | _ => checkTree ords tips BL (splitHalf (getAx k.val) false P) left
    okL && match right with
      | .pruneOrd u l => hasOrd ords u l && ordDead BR u l
      | .pruneTip i0 i1 f => hasTip tips i0 i1 f && tipDead BR i0 i1 f
      | _ => checkTree ords tips BR (splitHalf (getAx k.val) true P) right

def checkSWAR (H T : ℕ) (ords : List (Idx × Idx)) (tips : List (Idx × Idx × Bool))
    (tr : SWARTree) : Bool :=
  checkTree ords tips rootBox (mulMask 10 H T) tr

/-! ## 3. Lane Arithmetic & Mask Characterization -/

def lane (X i : ℕ) : ℕ := (X >>> (W * i)) &&& ((1 <<< W) - 1)

private lemma W_eq : W = 32 := rfl
private lemma SCALE_eq : SCALE = 16777216 := rfl
private lemma BIAS_eq : BIAS = 268435456 := rfl
private lemma THRESH_eq : THRESH = 81049 := rfl
private lemma N3_eq : N3 = 59049 := rfl
private lemma two_pow_W_eq : 2 ^ W = 4294967296 := rfl

private lemma pow3_pos (n : ℕ) : 0 < pow3 n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [pow3]; omega

private lemma pow3_dvd_pow3 {a b : ℕ} (h : a < b) : 3 * pow3 a ∣ pow3 b := by
  have hex : ∃ m, b = a + 1 + m := ⟨b - a - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hex
  clear h
  induction m with
  | zero => exact ⟨1, by simp [pow3]⟩
  | succ r ihr =>
    obtain ⟨q, hq⟩ := ihr
    refine ⟨3 * q, ?_⟩
    rw [show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega, pow3, hq]
    ring

private lemma lane_eq_div_mod (X i : ℕ) : lane X i = (X / 2 ^ (W * i)) % 2 ^ W := by
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private lemma lane_lt (X i : ℕ) : lane X i < 2 ^ W := by
  rw [lane_eq_div_mod]; exact Nat.mod_lt _ (by positivity)

private lemma lane_zero (i : ℕ) : lane 0 i = 0 := by simp [lane_eq_div_mod]

private lemma lane_testBit (X i b : ℕ) :
    (lane X i).testBit b = (decide (b < W) && X.testBit (W * i + b)) := by
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]

private lemma lane_land (X Y i : ℕ) : lane (X &&& Y) i = lane X i &&& lane Y i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, lane_testBit, lane_testBit, lane_testBit, Nat.testBit_and]
  by_cases h : b < W <;> simp [h]

private lemma lane_shiftLeft (X s i : ℕ) :
    lane (X <<< (W * s)) i = if s ≤ i then lane X (i - s) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · rw [if_pos hs, lane_testBit]
    by_cases hb : b < W
    · have hle : W * s ≤ W * i := Nat.mul_le_mul_left W hs
      have h1 : W * s ≤ W * i + b := by omega
      have h2 : W * i + b - W * s = W * (i - s) + b := by
        rw [Nat.mul_sub]; omega
      simp [hb, h1, h2]
    · simp [hb]
  · rw [if_neg hs, Nat.zero_testBit]
    by_cases hb : b < W
    · have h1 : ¬W * s ≤ W * i + b := by
        have : W * (i + 1) ≤ W * s := Nat.mul_le_mul_left W (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      simp [hb, h1]
    · simp [hb]

private lemma lane_shiftRight (X s i : ℕ) :
    lane (X >>> (W * s)) i = lane X (i + s) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, lane_testBit, Nat.testBit_shiftRight]
  have heq : W * s + (W * i + b) = W * (i + s) + b := by ring
  rw [heq]

private lemma lane_shiftRight_small {X r i : ℕ} (hr : r ≤ W)
    (hdiv : 2 ^ r ∣ lane X (i + 1)) :
    lane (X >>> r) i = lane X i / 2 ^ r := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, lane_testBit]
  by_cases hb : b < W
  · by_cases hbr : b + r < W
    · have heq : r + (W * i + b) = W * i + (b + r) := by omega
      simp [hb, hbr, heq]
    · have hge : W ≤ b + r := by omega
      have hlt : b + r - W < r := by omega
      have hbit0 : (lane X (i + 1)).testBit (b + r - W) = false := by
        obtain ⟨q, hq⟩ := hdiv
        rw [hq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ r = 2 ^ (b + r - W) * 2 ^ (r - (b + r - W)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        have hev : 2 ∣ 2 ^ (r - (b + r - W)) := dvd_pow_self 2 (by omega)
        obtain ⟨c, hc⟩ := hev
        rw [hc, Nat.mul_assoc, Nat.mul_mod_right]; rfl
      have hltW : b + r - W < W := by omega
      simp only [lane_testBit, hltW, decide_true, Bool.true_and] at hbit0
      have heq : r + (W * i + b) = W * (i + 1) + (b + r - W) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      simp only [hb, decide_true, Bool.true_and, hbr, decide_false, Bool.false_and]
      rw [heq]; exact hbit0
  · simp [hb, show ¬(b + r < W) by omega]

private lemma lane_shiftLeft_small {X r i : ℕ} (hr : r ≤ W)
    (hbound : ∀ j, lane X j < 2 ^ (W - r)) :
    lane (X <<< r) i = lane X i * 2 ^ r := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, Nat.testBit_shiftLeft, Nat.mul_comm (lane X i) (2 ^ r),
    Nat.testBit_two_pow_mul, lane_testBit]
  by_cases hb : b < W
  · by_cases hrb : r ≤ b
    · have h1 : r ≤ W * i + b := by omega
      have h2 : W * i + b - r = W * i + (b - r) := by omega
      have h3 : b - r < W := by omega
      simp [hb, hrb, h1, h2, h3]
    · by_cases hi : i = 0
      · subst hi; simp [hb, hrb]
      · have h1 : r ≤ W * i + b := by
          have : W ≤ W * i := Nat.le_mul_of_pos_right W (by omega)
          omega
        have hpos : W * i + b - r = W * (i - 1) + (W + b - r) := by
          have hWi : W * i = W * (i - 1) + W := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        have hbit0 : (lane X (i - 1)).testBit (W + b - r) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound (i - 1))
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have hltW : W + b - r < W := by omega
        simp only [lane_testBit, hltW, decide_true, Bool.true_and] at hbit0
        simp only [hb, decide_true, Bool.true_and, h1, hrb, decide_false, Bool.false_and]
        rw [hpos]; exact hbit0
  · by_cases hrb : r ≤ b
    · simp only [hb, decide_false, Bool.false_and, hrb, decide_true, Bool.true_and]
      by_cases hbrW : b - r < W
      · have hbit0 : (lane X i).testBit (b - r) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound i) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp only [lane_testBit, hbrW, decide_true, Bool.true_and] at hbit0
        simp [hbrW, hbit0]
      · simp [hbrW]
    · simp [hb, hrb]

private lemma lane_shiftRight_masked {X r i : ℕ} (hr : r ≤ 4)
    (hbound : lane X i < 2 ^ 28) :
    (lane (X >>> r) i) &&& ((1 <<< 28) - 1) = lane X i / 2 ^ r := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    lane_testBit, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, lane_testBit]
  by_cases hb : b < 28
  · have hbW : b < W := by rw [W_eq]; omega
    have hbrW : b + r < W := by rw [W_eq]; omega
    have heq : r + (W * i + b) = W * i + (b + r) := by omega
    simp [hb, hbW, hbrW, heq]
  · have hlt : lane X i < 2 ^ (b + r) :=
      lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega))
    have h0 : (lane X i).testBit (b + r) = false := Nat.testBit_lt_two_pow hlt
    rw [lane_testBit] at h0
    simp only [hb, decide_false, Bool.and_false]
    by_cases hbrW : b + r < W
    · simp only [hbrW, decide_true, Bool.true_and] at h0 ⊢
      exact h0.symm
    · simp [hbrW]

private lemma lane_add_of_bound {X Y : ℕ} (hb : ∀ i, lane X i + lane Y i < 2 ^ W) :
    ∀ i, lane (X + Y) i = lane X i + lane Y i := by
  have aux : ∀ i (A B : ℕ), (∀ j, lane A j + lane B j < 2 ^ W) →
      lane (A + B) i = lane A i + lane B i := by
    intro i
    induction i with
    | zero =>
      intro A B h
      have h0 := h 0
      simp only [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0 ⊢
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
    | succ m ih =>
      intro A B h
      have h0 := h 0
      simp only [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
      have hdiv : (A + B) / 2 ^ W = A / 2 ^ W + B / 2 ^ W := by
        have hA := (Nat.div_add_mod A (2 ^ W)).symm
        have hB := (Nat.div_add_mod B (2 ^ W)).symm
        have hsum : A + B = 2 ^ W * (A / 2 ^ W + B / 2 ^ W) + (A % 2 ^ W + B % 2 ^ W) := by
          conv_lhs => rw [hA, hB]
          ring
        rw [hsum, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h0, Nat.add_zero]
      have hstep : ∀ Z k, lane Z (k + 1) = lane (Z / 2 ^ W) k := fun Z k => by
        rw [lane_eq_div_mod, lane_eq_div_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show W * (k + 1) = W + W * k by ring]
      rw [hstep (A + B) m, hstep A m, hstep B m, hdiv]
      exact ih (A / 2 ^ W) (B / 2 ^ W) fun j => by
        rw [← hstep A j, ← hstep B j]; exact h (j + 1)
  exact fun i => aux i X Y hb

private lemma lane_rep3 {X m : ℕ} (hzero : ∀ i ≥ m, lane X i = 0) (i : ℕ) :
    lane (rep3 X (W * m)) i = if i < 3 * m then lane X (i % m) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mul_zero, rep3, Nat.shiftLeft_zero, Nat.not_lt_zero, ↓reduceIte]
    have hX0 : X = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have := lane_testBit X (k / W) (k % W)
      have hltW : k % W < W := Nat.mod_lt _ (by rw [W_eq]; omega)
      rw [hzero _ (Nat.zero_le _), Nat.zero_testBit] at this
      simp only [hltW, decide_true, Bool.true_and, Nat.div_add_mod] at this
      rw [Nat.zero_testBit]; exact this.symm
    subst hX0; exact lane_zero i
  · have hsh1 : ∀ j, lane (X <<< (W * m)) j = if m ≤ j then lane X (j - m) else 0 :=
      lane_shiftLeft X m
    have hsh2 : ∀ j, lane (X <<< (2 * (W * m))) j = if 2 * m ≤ j then lane X (j - 2 * m) else 0 := by
      intro j
      rw [show 2 * (W * m) = W * (2 * m) by ring]
      exact lane_shiftLeft X (2 * m) j
    have hb1 : ∀ j, lane X j + lane (X <<< (W * m)) j < 2 ^ W := fun j => by
      rw [hsh1]
      by_cases h1 : j < m
      · rw [if_neg (by omega), Nat.add_zero]; exact lane_lt X j
      · rw [hzero j (by omega), Nat.zero_add, if_pos (by omega)]; exact lane_lt X (j - m)
    have h1eq : ∀ j, lane (X + (X <<< (W * m))) j =
        if j < m then lane X j else if j < 2 * m then lane X (j - m) else 0 := fun j => by
      rw [lane_add_of_bound hb1 j, hsh1]
      by_cases h1 : j < m
      · simp [h1, show ¬m ≤ j by omega]
      · rw [hzero j (by omega), Nat.zero_add, if_neg h1, if_pos (by omega)]
        by_cases h2 : j < 2 * m
        · rw [if_pos h2]
        · rw [if_neg h2, hzero (j - m) (by omega)]
    have hb2 : ∀ j, lane (X + (X <<< (W * m))) j + lane (X <<< (2 * (W * m))) j < 2 ^ W := fun j => by
      rw [h1eq j, hsh2 j]
      by_cases h2 : j < 2 * m
      · rw [if_neg (show ¬2 * m ≤ j by omega), Nat.add_zero]
        split_ifs <;> exact lane_lt _ _
      · rw [if_neg (show ¬j < m by omega), if_neg h2, Nat.zero_add, if_pos (by omega)]
        exact lane_lt _ _
    unfold rep3
    rw [lane_add_of_bound hb2 i, h1eq i, hsh2 i]
    by_cases h1 : i < m
    · have hmod : i % m = i := Nat.mod_eq_of_lt h1
      simp [h1, show i < 3 * m by omega, show ¬2 * m ≤ i by omega, hmod]
    · by_cases h2 : i < 2 * m
      · have hmod : i % m = i - m := by
          have : i = (i - m) + m := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [h1, h2, show i < 3 * m by omega, show ¬2 * m ≤ i by omega, hmod]
      · by_cases h3 : i < 3 * m
        · have hmod : i % m = i - 2 * m := by
            have : i = (i - 2 * m) + m * 2 := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp [h1, h2, h3, show 2 * m ≤ i by omega, hmod]
        · simp [h1, h2, h3, show 2 * m ≤ i by omega, hzero (i - 2 * m) (by omega)]

private lemma lane_buildAllLoop : ∀ (n m acc : ℕ),
    (∀ i ≥ m, lane acc i = 0) →
    ∀ i, lane (buildAllLoop n (W * m) acc) i = if i < m * pow3 n then lane acc (i % m) else 0
  | 0, m, acc, hzero, i => by
    simp only [buildAllLoop, pow3, Nat.mul_one]
    by_cases h : i < m
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h, hzero i (by omega)]
  | n + 1, m, acc, hzero, i => by
    simp only [buildAllLoop, pow3]
    rw [show 3 * (W * m) = W * (3 * m) by ring]
    have hzero' : ∀ j ≥ 3 * m, lane (rep3 acc (W * m)) j = 0 := fun j hj => by
      rw [lane_rep3 hzero j, if_neg (by omega)]
    rw [lane_buildAllLoop n (3 * m) (rep3 acc (W * m)) hzero' i]
    have hmul : 3 * m * pow3 n = m * (3 * pow3 n) := by ring
    rw [hmul]
    by_cases h : i < m * (3 * pow3 n)
    · simp only [h, ↓reduceIte]
      rw [lane_rep3 hzero (i % (3 * m))]
      by_cases hm0 : m = 0
      · subst hm0; simp at h
      · have hlt : i % (3 * m) < 3 * m := Nat.mod_lt _ (by omega)
        rw [if_pos hlt]
        have hmod : (i % (3 * m)) % m = i % m := Nat.mod_mod_of_dvd i ⟨3, by ring⟩
        rw [hmod]
    · simp only [h, ↓reduceIte]

private lemma lane_buildAll {v : ℕ} (hv : v < 2 ^ W) (i : ℕ) :
    lane (buildAll v) i = if i < N3 then v else 0 := by
  unfold buildAll
  have hzero : ∀ j ≥ 1, lane v j = 0 := fun j hj => by
    rw [lane_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega)
      (Nat.le_mul_of_pos_right W (by omega)))), Nat.zero_mod]
  have h := lane_buildAllLoop 10 1 v hzero i
  simp only [Nat.mul_one, Nat.one_mul, Nat.mod_one] at h
  rw [h]
  have hv0 : lane v 0 = v := by
    rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
  have hN3 : pow3 10 = N3 := rfl
  rw [hv0, hN3]

private lemma lane_buildDig0Loop : ∀ (n d k acc : ℕ),
    (∀ i ≥ pow3 d, lane acc i = 0) →
    (∀ i < pow3 d, lane acc i =
      if k < d then (if (i / pow3 k) % 3 = 0 then lane acc 0 else 0) else lane acc 0) →
    ∀ i, lane (buildDig0Loop n d k (W * pow3 d) acc) i =
      if i < pow3 (d + n) then
        if k < d + n then (if (i / pow3 k) % 3 = 0 then lane acc 0 else 0) else lane acc 0
      else 0
  | 0, d, k, acc, hzero, hval, i => by
    simp only [buildDig0Loop, Nat.add_zero]
    by_cases hi : i < pow3 d
    · rw [if_pos hi, hval i hi]
    · rw [if_neg hi, hzero i (by omega)]
  | n + 1, d, k, acc, hzero, hval, i => by
    simp only [buildDig0Loop]
    rw [show 3 * (W * pow3 d) = W * pow3 (d + 1) by simp only [pow3]; ring]
    have hp3d : 0 < pow3 d := pow3_pos d
    have hacc0 : lane (if d == k then acc else rep3 acc (W * pow3 d)) 0 = lane acc 0 := by
      split_ifs
      · rfl
      · rw [lane_rep3 hzero 0, if_pos (by omega), Nat.zero_mod]
    have hzero' : ∀ j ≥ pow3 (d + 1), lane (if d == k then acc else rep3 acc (W * pow3 d)) j = 0 := fun j hj => by
      simp only [pow3] at hj
      split_ifs
      · exact hzero j (by omega)
      · rw [lane_rep3 hzero j, if_neg (by omega)]
    have hval' : ∀ j < pow3 (d + 1), lane (if d == k then acc else rep3 acc (W * pow3 d)) j =
        if k < d + 1 then (if (j / pow3 k) % 3 = 0 then lane (if d == k then acc else rep3 acc (W * pow3 d)) 0 else 0)
        else lane (if d == k then acc else rep3 acc (W * pow3 d)) 0 := by
      intro j hj
      rw [hacc0]
      simp only [pow3] at hj
      by_cases hdk : d = k
      · subst hdk
        simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_succ_self]
        by_cases hlt : j < pow3 d
        · have hdiv0 : j / pow3 d = 0 := Nat.div_eq_of_lt hlt
          rw [if_pos (by simp [hdiv0]), hval j hlt, if_neg (lt_irrefl d)]
        · have hge1 : 1 ≤ j / pow3 d := (Nat.le_div_iff_mul_le hp3d).mpr (by omega)
          have hlt3 : j / pow3 d < 3 := (Nat.div_lt_iff_lt_mul hp3d).mpr (by omega)
          have hne0 : (j / pow3 d) % 3 ≠ 0 := by rw [Nat.mod_eq_of_lt hlt3]; omega
          rw [if_neg hne0, hzero j (by omega)]
      · have hbeq : (d == k) = false := beq_false_of_ne hdk
        rw [hbeq, if_neg (by decide), lane_rep3 hzero j, if_pos hj]
        have hlt : j % pow3 d < pow3 d := Nat.mod_lt j hp3d
        rw [hval (j % pow3 d) hlt]
        by_cases hkd : k < d
        · simp only [hkd, show k < d + 1 by omega, ↓reduceIte]
          obtain ⟨q, hq⟩ := pow3_dvd_pow3 hkd
          have hdiv_mod : (j % pow3 d) / pow3 k % 3 = (j / pow3 k) % 3 := by
            have hj_eq : j = pow3 d * (j / pow3 d) + j % pow3 d := (Nat.div_add_mod j (pow3 d)).symm
            have hq1 : pow3 d * (j / pow3 d) = pow3 k * (3 * q * (j / pow3 d)) := by rw [hq]; ring
            have h1 : j / pow3 k = 3 * q * (j / pow3 d) + (j % pow3 d) / pow3 k := by
              conv_lhs => rw [hj_eq, hq1]
              rw [Nat.mul_add_div (pow3_pos k)]
            rw [h1, show 3 * q * (j / pow3 d) = 3 * (q * (j / pow3 d)) by ring, Nat.mul_add_mod]
          rw [hdiv_mod]
        · simp only [hkd, show ¬(k < d + 1) by omega, ↓reduceIte]
    have hrec := lane_buildDig0Loop n (d + 1) k _ hzero' hval' i
    rw [hacc0, show d + 1 + n = d + (n + 1) by omega] at hrec
    exact hrec

private lemma lane_buildDig0 {k v : ℕ} (hk : k < 10) (hv : v < 2 ^ W) (i : ℕ) :
    lane (buildDig0 k v) i = if i < N3 ∧ (i / pow3 k) % 3 = 0 then v else 0 := by
  unfold buildDig0
  have hzero : ∀ j ≥ pow3 0, lane v j = 0 := fun j hj => by
    simp only [pow3] at hj
    rw [lane_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega)
      (Nat.le_mul_of_pos_right W (by omega)))), Nat.zero_mod]
  have hval : ∀ j < pow3 0, lane v j =
      if k < 0 then (if (j / pow3 k) % 3 = 0 then lane v 0 else 0) else lane v 0 := fun j hj => by
    simp only [pow3] at hj
    have : j = 0 := by omega
    subst this; simp
  have h := lane_buildDig0Loop 10 0 k v hzero hval i
  have hv0 : lane v 0 = v := by
    rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
  have hN3 : pow3 10 = N3 := rfl
  have hp0 : pow3 0 = 1 := rfl
  rw [hp0, Nat.mul_one, Nat.zero_add, hv0, hN3, if_pos hk] at h
  rw [h]
  by_cases h1 : i < N3 <;> by_cases h2 : (i / pow3 k) % 3 = 0 <;> simp [h1, h2]

/-! ## 4. Bernstein Polynomial Evaluation & Soundness of `mulMask`, `splitHalf`, `sosAxis` -/

noncomputable section

def bern2 : ℕ → ℝ → ℝ
  | 0, t => (1 - t) ^ 2
  | 1, t => 2 * t * (1 - t)
  | _, t => t ^ 2

private lemma bern2_nonneg (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bern2 d t := by
  match d with
  | 0 => simp only [bern2]; exact sq_nonneg _
  | 1 => simp only [bern2]; nlinarith
  | _ + 2 => simp only [bern2]; exact sq_nonneg _

private lemma bern2_sum (t : ℝ) : bern2 0 t + bern2 1 t + bern2 2 t = 1 := by
  simp only [bern2]; ring

def dig (k idx : ℕ) : ℕ := (idx / pow3 k) % 3

private lemma shift_lt_N3 {k : Idx} {i r : ℕ} (hr : r < 3) (hi : i < N3) (hd0 : dig k.val i = 0) :
    i + r * pow3 k.val < N3 := by
  have hs_pos := pow3_pos k.val
  have hdiv3 : 3 * pow3 k.val ∣ N3 := pow3_dvd_pow3 k.isLt
  obtain ⟨Q, hQ⟩ := hdiv3
  have hq : i / pow3 k.val < 3 * Q :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [show 3 * Q * pow3 k.val = N3 by rw [hQ]; ring]; exact hi)
  have hle : i / pow3 k.val + r < 3 * Q := by unfold dig at hd0; omega
  have hi_eq := (Nat.div_add_mod i (pow3 k.val)).symm
  have hrm := Nat.mod_lt i hs_pos
  have hmul : (i / pow3 k.val + r) * pow3 k.val + pow3 k.val ≤ 3 * Q * pow3 k.val := by
    have : i / pow3 k.val + r + 1 ≤ 3 * Q := hle
    have := Nat.mul_le_mul_right (pow3 k.val) this
    linarith
  have hQ' : N3 = 3 * Q * pow3 k.val := by rw [hQ]; ring
  rw [hQ']; linarith

private lemma dig_add_mul {k idx r : ℕ} (hr : r < 3) (hd0 : dig k idx = 0) :
    dig k (idx + r * pow3 k) = r := by
  unfold dig at hd0 ⊢
  rw [Nat.add_mul_div_right _ _ (pow3_pos k), Nat.add_mod, hd0, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt hr]

def B10 (idx : ℕ) (t : Fin 10 → ℝ) : ℝ :=
  ∏ k : Fin 10, bern2 (dig k.val idx) (t k)

private lemma B10_nonneg (idx : ℕ) {t : Fin 10 → ℝ} (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 1) :
    0 ≤ B10 idx t :=
  Finset.prod_nonneg fun k _ => bern2_nonneg _ (ht k).1 (ht k).2

def Bn : (n : ℕ) → ℕ → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | n + 1, idx, t => Bn n (idx % pow3 n) (fun k => t k.castSucc) * bern2 (idx / pow3 n) (t (Fin.last n))

private lemma Bn_sum : ∀ (n : ℕ) (t : Fin n → ℝ), ∑ idx ∈ Finset.range (pow3 n), Bn n idx t = 1
  | 0, _ => by simp [pow3, Bn]
  | n + 1, t => by
    have hp3_pos := pow3_pos n
    have hsplit : Finset.range (pow3 (n + 1)) =
        (Finset.range (pow3 n)) ∪
        ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) ∪
        ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, pow3]
      constructor
      · intro hx
        by_cases h1 : x < pow3 n
        · exact .inl (.inl h1)
        · by_cases h2 : x < 2 * pow3 n
          · exact .inl (.inr ⟨x - pow3 n, by omega, by omega⟩)
          · exact .inr ⟨x - 2 * pow3 n, by omega, by omega⟩
      · rintro ((h | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> omega
    have hd1 : Disjoint (Finset.range (pow3 n)) ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_range, Finset.mem_image] at h1 h2; obtain ⟨i, _, rfl⟩ := h2; omega
    have hd2 : Disjoint (Finset.range (pow3 n) ∪ (Finset.range (pow3 n)).image (fun i => i + pow3 n))
        ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at h1 h2
        obtain ⟨i, _, rfl⟩ := h2; rcases h1 with h1 | ⟨j, hj, hje⟩ <;> omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hs0 : ∑ i ∈ Finset.range (pow3 n), Bn (n + 1) i t =
        (∑ i ∈ Finset.range (pow3 n), Bn n i (fun k => t k.castSucc)) * bern2 0 (t (Fin.last n)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      have hilt := Finset.mem_range.mp hi
      simp [Bn, Nat.mod_eq_of_lt hilt, Nat.div_eq_of_lt hilt]
    have hs1 : ∑ i ∈ Finset.range (pow3 n), Bn (n + 1) (i + pow3 n) t =
        (∑ i ∈ Finset.range (pow3 n), Bn n i (fun k => t k.castSucc)) * bern2 1 (t (Fin.last n)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      have hilt := Finset.mem_range.mp hi
      simp [Bn, Nat.add_mod_right, Nat.mod_eq_of_lt hilt, Nat.add_div_right _ hp3_pos, Nat.div_eq_of_lt hilt]
    have hs2 : ∑ i ∈ Finset.range (pow3 n), Bn (n + 1) (i + 2 * pow3 n) t =
        (∑ i ∈ Finset.range (pow3 n), Bn n i (fun k => t k.castSucc)) * bern2 2 (t (Fin.last n)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      have hilt := Finset.mem_range.mp hi
      have hmod : (i + 2 * pow3 n) % pow3 n = i := by
        rw [Nat.mul_comm 2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hilt]
      have hdiv : (i + 2 * pow3 n) / pow3 n = 2 := by
        rw [Nat.add_mul_div_right _ _ hp3_pos, Nat.div_eq_of_lt hilt, Nat.zero_add]
      simp [Bn, hmod, hdiv]
    rw [hs0, hs1, hs2, Bn_sum n, one_mul, one_mul, one_mul, bern2_sum]

private lemma Bn_eq_prod : ∀ (n idx : ℕ) (_ : idx < pow3 n) (t : Fin n → ℝ),
    Bn n idx t = ∏ k : Fin n, bern2 (dig k.val idx) (t k)
  | 0, _, _, _ => by simp [Bn]
  | n + 1, idx, hidx, t => by
    have hp3_pos := pow3_pos n
    rw [Fin.prod_univ_castSucc, Bn, Bn_eq_prod n (idx % pow3 n) (Nat.mod_lt _ hp3_pos)]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      unfold dig
      obtain ⟨q, hq⟩ := pow3_dvd_pow3 k.isLt
      have hj_eq : idx = pow3 n * (idx / pow3 n) + idx % pow3 n := (Nat.div_add_mod idx (pow3 n)).symm
      have hq1 : pow3 n * (idx / pow3 n) = pow3 k.val * (3 * q * (idx / pow3 n)) := by rw [hq]; ring
      have h1 : idx / pow3 k.val = 3 * q * (idx / pow3 n) + (idx % pow3 n) / pow3 k.val := by
        conv_lhs => rw [hj_eq, hq1]
        rw [Nat.mul_add_div (pow3_pos k.val)]
      simp only [Fin.val_castSucc]
      rw [h1, show 3 * q * (idx / pow3 n) = 3 * (q * (idx / pow3 n)) by ring, Nat.mul_add_mod]
    · congr 1; unfold dig
      simp only [Fin.val_last]
      have hlt3 : idx / pow3 n < 3 := (Nat.div_lt_iff_lt_mul hp3_pos).mpr (by simpa [pow3] using hidx)
      exact (Nat.mod_eq_of_lt hlt3).symm

private lemma B10_sum (t : Fin 10 → ℝ) : ∑ idx ∈ Finset.range N3, B10 idx t = 1 := by
  have hN3 : N3 = pow3 10 := rfl
  rw [hN3, ← Bn_sum 10 t]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  exact (Bn_eq_prod 10 idx (Finset.mem_range.mp hidx) t).symm

def evalP (P : ℕ) (t : Fin 10 → ℝ) : ℝ :=
  ∑ idx ∈ Finset.range N3, (lane P idx : ℝ) * B10 idx t

def evalD (D : ℕ) (t : Fin 10 → ℝ) : ℝ :=
  ∑ idx ∈ Finset.range N3, ((lane D idx : ℝ) - (BIAS : ℝ)) * B10 idx t

def evalPn (n P : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ idx ∈ Finset.range (pow3 n), (lane P idx : ℝ) * Bn n idx t

private lemma evalP_eq_evalPn (P : ℕ) (t : Fin 10 → ℝ) : evalP P t = evalPn 10 P t := by
  unfold evalP evalPn
  have hN3 : N3 = pow3 10 := rfl
  rw [hN3]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  rw [Bn_eq_prod 10 idx (Finset.mem_range.mp hidx) t]; rfl

/-! ### 4.1 Exactness & Bounds of `mulMask` -/

private def maskAvg (n M : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ z ∈ Finset.range (2 ^ n), (if M.testBit z then (1 : ℝ) else 0) *
    ∏ k : Fin n, if z.testBit k.val then t k else 1 - t k

private lemma maskAvg_zero_left (n : ℕ) (t : Fin n → ℝ) : maskAvg n 0 t = 0 := by
  simp [maskAvg]

private lemma maskAvg_succ (n M : ℕ) (t : Fin (n + 1) → ℝ) :
    maskAvg (n + 1) M t =
      (1 - t (Fin.last n)) * maskAvg n (M &&& ((1 <<< (1 <<< n)) - 1)) (fun k => t k.castSucc) +
      t (Fin.last n) * maskAvg n (M >>> (1 <<< n)) (fun k => t k.castSucc) := by
  unfold maskAvg
  have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
  have hsh : (1 : ℕ) <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h2n, Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hzlt : z < 2 ^ n := Finset.mem_range.mp hz
    have hbit : ((M &&& ((1 <<< (1 <<< n)) - 1)).testBit z) = M.testBit z := by
      rw [hsh, Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        decide_eq_true hzlt, Bool.and_true]
    have htop : z.testBit n = false := Nat.testBit_lt_two_pow hzlt
    rw [hbit, Fin.prod_univ_castSucc, Fin.val_last, htop]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc]
    ring
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hzlt : z < 2 ^ n := Finset.mem_range.mp hz
    have hbit : (M >>> (1 <<< n)).testBit z = M.testBit (2 ^ n + z) := by
      rw [hsh, Nat.testBit_shiftRight]
    have htop : (2 ^ n + z).testBit n = true := by
      rw [Nat.add_comm, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
        Nat.div_eq_of_lt hzlt]; rfl
    have hlo : ∀ k : Fin n, (2 ^ n + z).testBit k.val = z.testBit k.val := fun k => by
      have hk : k.val < n := k.isLt
      have hpow : 2 ^ n = 2 ^ k.val * 2 ^ (n - k.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        Nat.mul_add_div (by positivity)]
      have hev : 2 ∣ 2 ^ (n - k.val) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := hev
      rw [hc, Nat.mul_add_mod]
    rw [hbit, Fin.prod_univ_castSucc, Fin.val_last, htop]
    have hprod_eq : (∏ k : Fin n, if (2 ^ n + z).testBit k.val then t k.castSucc else 1 - t k.castSucc) =
        ∏ k : Fin n, if z.testBit k.val then t k.castSucc else 1 - t k.castSucc :=
      Finset.prod_congr rfl fun k _ => by rw [hlo k]
    simp only [↓reduceIte, Fin.val_castSucc]
    rw [hprod_eq]; ring

private lemma mulMask_sound : ∀ (n : ℕ) (_ : n ≤ 10) (H T : ℕ),
    (∀ i ≥ pow3 n, lane (mulMask n H T) i = 0) ∧
    (∀ i, lane (mulMask n H T) i ≤ SCALE) ∧
    (∀ i, 2 ^ (24 - n) ∣ lane (mulMask n H T) i) ∧
    (∀ t : Fin n → ℝ, evalPn n (mulMask n H T) t = (SCALE : ℝ) * maskAvg n H t * maskAvg n T t)
  | 0, _, H, T => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [pow3] at hi
      unfold mulMask
      split_ifs
      · rw [lane_eq_div_mod]
        have hlt : SCALE < 2 ^ (W * i) := by
          rw [SCALE_eq, W_eq]
          have : 2 ^ 24 < 2 ^ (32 * i) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
      · exact lane_zero i
    · intro i
      unfold mulMask
      split_ifs
      · by_cases hi : i = 0
        · subst hi; rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, two_pow_W_eq, SCALE_eq]
        · rw [lane_eq_div_mod]
          have hlt : SCALE < 2 ^ (W * i) := by
            rw [SCALE_eq, W_eq]
            have : 2 ^ 24 < 2 ^ (32 * i) := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact Nat.zero_le _
      · rw [lane_zero]; exact Nat.zero_le _
    · intro i
      unfold mulMask
      split_ifs
      · by_cases hi : i = 0
        · subst hi
          have hlane0 : lane SCALE 0 = 2 ^ 24 := by
            rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, two_pow_W_eq, SCALE_eq]; decide
          rw [hlane0]
        · rw [lane_eq_div_mod]
          have hlt : SCALE < 2 ^ (W * i) := by
            rw [SCALE_eq, W_eq]
            have : 2 ^ 24 < 2 ^ (32 * i) := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]; exact dvd_zero _
      · rw [lane_zero]; exact dvd_zero _
    · intro t
      unfold evalPn mulMask maskAvg
      simp only [pow3, Nat.pow_zero, Finset.range_one, Finset.sum_singleton, Bn, mul_one]
      have hH : (H &&& 1 == 1) = H.testBit 0 := by
        rw [Nat.testBit_zero, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one H with h | h <;> simp [h]
      have hT : (T &&& 1 == 1) = T.testBit 0 := by
        rw [Nat.testBit_zero, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one T with h | h <;> simp [h]
      have hlS : lane SCALE 0 = SCALE := by
        rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, two_pow_W_eq, SCALE_eq]
      rw [hH, hT]
      cases H.testBit 0 <;> cases T.testBit 0 <;> simp [lane_zero, hlS]
  | n + 1, hn, H, T => by
    by_cases hzero : (H == 0 || T == 0) = true
    · have hmul : mulMask (n + 1) H T = 0 := by unfold mulMask; rw [if_pos hzero]
      rw [hmul]
      refine ⟨fun i _ => lane_zero i, fun i => by rw [lane_zero]; exact Nat.zero_le _,
        fun i => by rw [lane_zero]; exact dvd_zero _, fun t => ?_⟩
      simp only [evalPn, lane_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      simp only [Bool.or_eq_true, beq_iff_eq] at hzero
      rcases hzero with rfl | rfl <;> simp [maskAvg_zero_left]
    · have hmul : mulMask (n + 1) H T =
          let half := 1 <<< n
          let loMask := (1 <<< half) - 1
          let H0 := H &&& loMask
          let H1 := H >>> half
          let T0 := T &&& loMask
          let T1 := T >>> half
          let P0 := mulMask n H0 T0
          let P1 := (mulMask n H0 T1 + mulMask n H1 T0) >>> 1
          let P2 := mulMask n H1 T1
          let s := W * pow3 n
          P0 + (P1 <<< s) + (P2 <<< (2 * s)) := by
        conv_lhs => unfold mulMask
        rw [if_neg hzero]
      set half := 1 <<< n
      set loMask := (1 <<< half) - 1
      set H0 := H &&& loMask
      set H1 := H >>> half
      set T0 := T &&& loMask
      set T1 := T >>> half
      set P0 := mulMask n H0 T0
      set A1 := mulMask n H0 T1
      set B1 := mulMask n H1 T0
      set P1 := (A1 + B1) >>> 1
      set P2 := mulMask n H1 T1
      obtain ⟨hz0, hb0, hd0, he0⟩ := mulMask_sound n (by omega) H0 T0
      obtain ⟨hzA, hbA, hdA, heA⟩ := mulMask_sound n (by omega) H0 T1
      obtain ⟨hzB, hbB, hdB, heB⟩ := mulMask_sound n (by omega) H1 T0
      obtain ⟨hz2, hb2, hd2, he2⟩ := mulMask_sound n (by omega) H1 T1
      have hAB_bound : ∀ i, lane A1 i + lane B1 i < 2 ^ W := fun i => by
        have := hbA i; have := hbB i; dsimp only [A1, B1]; rw [two_pow_W_eq]; rw [SCALE_eq] at *; omega
      have hAB_lane : ∀ i, lane (A1 + B1) i = lane A1 i + lane B1 i :=
        lane_add_of_bound hAB_bound
      have h2dvd : ∀ i, 2 ^ (24 - n) ∣ lane (A1 + B1) i := fun i => by
        rw [hAB_lane i]; exact dvd_add (hdA i) (hdB i)
      have h2_div1 : ∀ i, 2 ^ 1 ∣ lane (A1 + B1) i := fun i =>
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ 24 - n)) (h2dvd i)
      have hP1_lane : ∀ i, lane P1 i = (lane A1 i + lane B1 i) / 2 := fun i => by
        have h := lane_shiftRight_small (X := A1 + B1) (r := 1) (i := i) (by rw [W_eq]; omega) (h2_div1 (i + 1))
        simpa [P1, hAB_lane i] using h
      have hz1 : ∀ i ≥ pow3 n, lane P1 i = 0 := fun i hi => by
        rw [hP1_lane i, hzA i hi, hzB i hi]
      have hb1 : ∀ i, lane P1 i ≤ SCALE := fun i => by
        rw [hP1_lane i]; have := hbA i; have := hbB i; dsimp only [A1, B1]; omega
      have hd1 : ∀ i, 2 ^ (24 - (n + 1)) ∣ lane P1 i := fun i => by
        rw [hP1_lane i]
        have hpow : 2 ^ (24 - n) = 2 ^ (24 - (n + 1)) * 2 := by
          rw [← Nat.pow_succ, show (24 - (n + 1)).succ = 24 - n by omega]
        obtain ⟨q, hq⟩ := h2dvd i
        rw [hAB_lane i] at hq
        rw [hq, hpow, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
        exact dvd_mul_right _ _
      have hsh1 : ∀ i, lane (P1 <<< (W * pow3 n)) i = if pow3 n ≤ i then lane P1 (i - pow3 n) else 0 :=
        lane_shiftLeft P1 (pow3 n)
      have hsh2 : ∀ i, lane (P2 <<< (2 * (W * pow3 n))) i =
          if 2 * pow3 n ≤ i then lane P2 (i - 2 * pow3 n) else 0 := fun i => by
        rw [show 2 * (W * pow3 n) = W * (2 * pow3 n) by ring]
        exact lane_shiftLeft P2 (2 * pow3 n) i
      have hsum1_b : ∀ i, lane P0 i + lane (P1 <<< (W * pow3 n)) i < 2 ^ W := fun i => by
        rw [hsh1 i]
        by_cases h1 : i < pow3 n
        · rw [if_neg (by omega), Nat.add_zero]; exact lane_lt _ _
        · rw [hz0 i (by omega), Nat.zero_add, if_pos (by omega)]; exact lane_lt _ _
      have hsum1_l : ∀ i, lane (P0 + (P1 <<< (W * pow3 n))) i =
          if i < pow3 n then lane P0 i else if i < 2 * pow3 n then lane P1 (i - pow3 n) else 0 := fun i => by
        rw [lane_add_of_bound hsum1_b i, hsh1 i]
        by_cases h1 : i < pow3 n
        · simp [h1, show ¬pow3 n ≤ i by omega]
        · rw [hz0 i (by omega), Nat.zero_add, if_neg h1, if_pos (by omega)]
          by_cases h2 : i < 2 * pow3 n
          · rw [if_pos h2]
          · rw [if_neg h2, hz1 (i - pow3 n) (by omega)]
      have hsum2_b : ∀ i, lane (P0 + (P1 <<< (W * pow3 n))) i + lane (P2 <<< (2 * (W * pow3 n))) i < 2 ^ W := fun i => by
        rw [hsum1_l i, hsh2 i]
        by_cases h2 : i < 2 * pow3 n
        · rw [if_neg (show ¬2 * pow3 n ≤ i by omega), Nat.add_zero]; split_ifs <;> exact lane_lt _ _
        · rw [if_neg (show ¬i < pow3 n by omega), if_neg h2, Nat.zero_add, if_pos (by omega)]; exact lane_lt _ _
      have hfinal : ∀ i, lane (mulMask (n + 1) H T) i =
          if i < pow3 n then lane P0 i
          else if i < 2 * pow3 n then lane P1 (i - pow3 n)
          else if i < 3 * pow3 n then lane P2 (i - 2 * pow3 n)
          else 0 := fun i => by
        rw [hmul]
        dsimp only
        rw [lane_add_of_bound hsum2_b i, hsum1_l i, hsh2 i]
        by_cases h1 : i < pow3 n
        · simp [h1, show ¬2 * pow3 n ≤ i by omega]
        · by_cases h2 : i < 2 * pow3 n
          · simp [h1, h2, show ¬2 * pow3 n ≤ i by omega]
          · by_cases h3 : i < 3 * pow3 n
            · simp [h1, h2, h3, show 2 * pow3 n ≤ i by omega]
            · simp only [h1, h2, h3, show 2 * pow3 n ≤ i by omega, ↓reduceIte, Nat.zero_add]
              exact hz2 (i - 2 * pow3 n) (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi; rw [hfinal i]; simp only [pow3] at hi; simp [show ¬i < pow3 n by omega, show ¬i < 2 * pow3 n by omega, show ¬i < 3 * pow3 n by omega]
      · intro i; rw [hfinal i]; split_ifs
        · exact hb0 i
        · exact hb1 _
        · exact hb2 _
        · exact Nat.zero_le _
      · intro i; rw [hfinal i]
        have hd_step : 2 ^ (24 - (n + 1)) ∣ 2 ^ (24 - n) := Nat.pow_dvd_pow 2 (by omega)
        split_ifs
        · exact dvd_trans hd_step (hd0 i)
        · exact hd1 _
        · exact dvd_trans hd_step (hd2 _)
        · exact dvd_zero _
      · intro t
        have hp3_pos := pow3_pos n
        unfold evalPn
        have hsplit : Finset.range (pow3 (n + 1)) =
            (Finset.range (pow3 n)) ∪
            ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) ∪
            ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, pow3]
          constructor
          · intro hx
            by_cases h1 : x < pow3 n
            · exact .inl (.inl h1)
            · by_cases h2 : x < 2 * pow3 n
              · exact .inl (.inr ⟨x - pow3 n, by omega, by omega⟩)
              · exact .inr ⟨x - 2 * pow3 n, by omega, by omega⟩
          · rintro ((h | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> omega
        have hdis1 : Disjoint (Finset.range (pow3 n)) ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_image] at h1 h2; obtain ⟨i, _, rfl⟩ := h2; omega
        have hdis2 : Disjoint (Finset.range (pow3 n) ∪ (Finset.range (pow3 n)).image (fun i => i + pow3 n))
            ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at h1 h2
            obtain ⟨i, _, rfl⟩ := h2; rcases h1 with h1 | ⟨j, hj, hje⟩ <;> omega
        rw [hsplit, Finset.sum_union hdis2, Finset.sum_union hdis1,
          Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_image (fun _ _ _ _ h => by omega)]
        let t' : Fin n → ℝ := fun k => t k.castSucc
        have hs0 : ∑ i ∈ Finset.range (pow3 n), (lane (mulMask (n + 1) H T) i : ℝ) * Bn (n + 1) i t =
            evalPn n P0 t' * bern2 0 (t (Fin.last n)) := by
          unfold evalPn; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hilt := Finset.mem_range.mp hi
          rw [hfinal i, if_pos hilt, Bn, Nat.mod_eq_of_lt hilt, Nat.div_eq_of_lt hilt]; ring
        have hs1 : ∑ i ∈ Finset.range (pow3 n), (lane (mulMask (n + 1) H T) (i + pow3 n) : ℝ) * Bn (n + 1) (i + pow3 n) t =
            ((evalPn n A1 t' + evalPn n B1 t') / 2) * bern2 1 (t (Fin.last n)) := by
          unfold evalPn
          rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt := Finset.mem_range.mp hi
          rw [hfinal (i + pow3 n), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, hP1_lane i]
          have hev : 2 ∣ lane A1 i + lane B1 i := by
            have := h2_div1 i; rw [hAB_lane i] at this; simpa using this
          have hcast : (((lane A1 i + lane B1 i) / 2 : ℕ) : ℝ) = ((lane A1 i : ℝ) + (lane B1 i : ℝ)) / 2 := by
            obtain ⟨q, hq⟩ := hev
            rw [hq, Nat.mul_div_cancel_left _ (by omega)]
            have hqR : ((lane A1 i : ℝ) + (lane B1 i : ℝ)) = 2 * (q : ℝ) := by exact_mod_cast hq
            linarith
          rw [hcast, Bn, Nat.add_mod_right, Nat.mod_eq_of_lt hilt,
            Nat.add_div_right _ hp3_pos, Nat.div_eq_of_lt hilt]
          ring
        have hs2 : ∑ i ∈ Finset.range (pow3 n), (lane (mulMask (n + 1) H T) (i + 2 * pow3 n) : ℝ) * Bn (n + 1) (i + 2 * pow3 n) t =
            evalPn n P2 t' * bern2 2 (t (Fin.last n)) := by
          unfold evalPn; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hilt := Finset.mem_range.mp hi
          have hmod : (i + 2 * pow3 n) % pow3 n = i := by
            rw [Nat.mul_comm 2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hilt]
          have hdiv : (i + 2 * pow3 n) / pow3 n = 2 := by
            rw [Nat.add_mul_div_right _ _ hp3_pos, Nat.div_eq_of_lt hilt, Nat.zero_add]
          rw [hfinal (i + 2 * pow3 n), if_neg (by omega), if_neg (by omega), if_pos (by omega),
            Nat.add_sub_cancel, Bn, hmod, hdiv]; ring
        rw [hs0, hs1, hs2, he0 t', heA t', heB t', he2 t', maskAvg_succ n H t, maskAvg_succ n T t]
        dsimp only [H0, H1, T0, T1, half, loMask, t']
        simp only [bern2]
        ring

private lemma maskAvg_eq_avg (M : ℕ) (q : Idx → I) :
    maskAvg 10 M (fun k => (q k : ℝ)) = Bundles.avg q (Bundles.ind ∘ read M) := by
  unfold maskAvg Bundles.avg
  let decode10 : ℕ → X := fun z k => z.testBit k.val
  symm
  apply Finset.sum_bij (fun (x : X) _ => Bundles.Profile.key x)
  · intro x _; exact Finset.mem_range.mpr (Bundles.Profile.key_lt x)
  · intro x _ y _ heq
    funext k
    have h1 := Bundles.Profile.key_bit x k
    have h2 := Bundles.Profile.key_bit y k
    rw [← h1, ← h2, heq]
  · intro z hz
    have hzlt : z < 2 ^ 10 := Finset.mem_range.mp hz
    refine ⟨decode10 z, Finset.mem_univ _, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 10
    · exact Bundles.Profile.key_bit (decode10 z) ⟨k, hk⟩
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Bundles.Profile.key_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro x _
    have hread : read M x = M.testBit (Bundles.Profile.key x) := rfl
    simp only [Function.comp_apply, Bundles.ind, hread, Bundles.mass]
    have hprod : (∏ k : Fin 10, if (Bundles.Profile.key x).testBit k.val then (q k : ℝ) else 1 - (q k : ℝ)) =
        ∏ k : Fin 10, prob (q k) (x k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Bundles.Profile.key_bit]
      cases x k <;> rfl
    rw [hprod]
    cases M.testBit (Bundles.Profile.key x) <;> simp [mul_comm]

/-! ### 4.2 Soundness of `splitHalf` and `sosAxis` -/

private lemma getAx_eq (k : Idx) : getAx k.val = mkAxis k.val := by
  fin_cases k <;> rfl

private lemma B10_split_axis (k : Idx) (idx : ℕ) (hd0 : dig k.val idx = 0)
    (t : Fin 10 → ℝ) :
    B10 idx t = (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 0 (t k) ∧
    B10 (idx + pow3 k.val) t = (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 1 (t k) ∧
    B10 (idx + 2 * pow3 k.val) t = (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 2 (t k) := by
  have hdig : ∀ (r : ℕ) (j : Idx), r < 3 →
      dig j.val (idx + r * pow3 k.val) = if j = k then r else dig j.val idx := by
    intro r j hr
    have hk_pos := pow3_pos k.val
    have hj_pos := pow3_pos j.val
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl]; exact dig_add_mul hr hd0
    · rw [if_neg hjk]; unfold dig
      rcases lt_or_gt_of_ne (fun he => hjk (Fin.ext he)) with hlt | hgt
      · obtain ⟨q, hq⟩ := pow3_dvd_pow3 hlt
        rw [hq, show r * (3 * pow3 j.val * q) = (3 * (r * q)) * pow3 j.val by ring,
          Nat.add_mul_div_right _ _ hj_pos, Nat.add_mul_mod_self_left]
      · obtain ⟨q, hq⟩ := pow3_dvd_pow3 hgt
        have hdiv_mod : (idx % pow3 j.val) / pow3 k.val % 3 = 0 := by
          have hj_eq : idx = pow3 j.val * (idx / pow3 j.val) + idx % pow3 j.val := (Nat.div_add_mod idx (pow3 j.val)).symm
          have hq1 : pow3 j.val * (idx / pow3 j.val) = pow3 k.val * (3 * q * (idx / pow3 j.val)) := by rw [hq]; ring
          have h1 : idx / pow3 k.val = 3 * q * (idx / pow3 j.val) + (idx % pow3 j.val) / pow3 k.val := by
            conv_lhs => rw [hj_eq, hq1]
            rw [Nat.mul_add_div hk_pos]
          have := hd0; unfold dig at this
          rw [h1, show 3 * q * (idx / pow3 j.val) = 3 * (q * (idx / pow3 j.val)) by ring,
            Nat.mul_add_mod] at this
          exact this
        have hq3 : (idx % pow3 j.val) / pow3 k.val < 3 * q := by
          have hltj : idx % pow3 j.val < 3 * q * pow3 k.val :=
            calc idx % pow3 j.val < pow3 j.val := Nat.mod_lt idx hj_pos
              _ = 3 * q * pow3 k.val := by rw [hq]; ring
          exact (Nat.div_lt_iff_lt_mul hk_pos).mpr hltj
        have hle_m : (idx % pow3 j.val) / pow3 k.val + r + 1 ≤ 3 * q := by omega
        have hmod_lt : idx % pow3 j.val + r * pow3 k.val < pow3 j.val := by
          have hrem := (Nat.div_add_mod (idx % pow3 j.val) (pow3 k.val)).symm
          have hrm_lt : (idx % pow3 j.val) % pow3 k.val < pow3 k.val := Nat.mod_lt _ hk_pos
          have hmul := Nat.mul_le_mul_right (pow3 k.val) hle_m
          have hq' : pow3 j.val = 3 * q * pow3 k.val := by rw [hq]; ring
          linarith
        have hj_eq : idx + r * pow3 k.val = pow3 j.val * (idx / pow3 j.val) + (idx % pow3 j.val + r * pow3 k.val) := by
          have := (Nat.div_add_mod idx (pow3 j.val)).symm; omega
        rw [hj_eq, Nat.mul_add_div hj_pos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  have hone (r : ℕ) (hr : r < 3) :
      B10 (idx + r * pow3 k.val) t =
        (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 r (t k) := by
    unfold B10
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [hdig r j hr, if_neg (Finset.mem_erase.mp hj).1]
    · rw [hdig r k hr, if_pos rfl]
  exact ⟨by simpa using hone 0 (by omega), by simpa using hone 1 (by omega), hone 2 (by omega)⟩

private lemma sum_range_N3_by_axis (k : Idx) (f : ℕ → ℝ) :
    ∑ idx ∈ Finset.range N3, f idx =
      ∑ idx ∈ (Finset.range N3).filter (fun i => dig k.val i = 0),
        (f idx + f (idx + pow3 k.val) + f (idx + 2 * pow3 k.val)) := by
  let S0 := (Finset.range N3).filter (fun i => dig k.val i = 0)
  let s := pow3 k.val
  have hs_pos := pow3_pos k.val
  have hdisj : ∀ (r1 r2 : ℕ), r1 < 3 → r2 < 3 → r1 ≠ r2 →
      Disjoint (S0.image (fun i => i + r1 * s)) (S0.image (fun i => i + r2 * s)) := by
    intro r1 r2 hr1 hr2 hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp h2
    have hv1 := dig_add_mul hr1 (Finset.mem_filter.mp hi1).2
    have hv2 := dig_add_mul hr2 (Finset.mem_filter.mp hi2).2
    rw [← heq] at hv1; exact hne (hv1.symm.trans hv2)
  have hunion : Finset.range N3 = S0 ∪ S0.image (fun i => i + s) ∪ S0.image (fun i => i + 2 * s) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, S0, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hx
      let r := dig k.val x
      have hr3 : r < 3 := Nat.mod_lt _ (by omega)
      have hrs_le : r * s ≤ x :=
        (Nat.mul_le_mul_right s (Nat.mod_le _ _)).trans (Nat.div_mul_le_self x s)
      have h0 : dig k.val (x - r * s) = 0 := by
        have hx_eq : x = (x - r * s) + r * s := (Nat.sub_add_cancel hrs_le).symm
        have hdiv : (x - r * s) / s + r = x / s := by
          conv_rhs => rw [hx_eq, Nat.add_mul_div_right _ _ hs_pos]
        dsimp only [s, r] at hdiv ⊢
        unfold dig at hdiv ⊢
        omega
      interval_cases hrv : r
      · exact .inl (.inl ⟨hx, hrv⟩)
      · exact .inl (.inr ⟨x - s, ⟨by omega, by simpa [hrv] using h0⟩, by omega⟩)
      · exact .inr ⟨x - 2 * s, ⟨by omega, by simpa [hrv] using h0⟩, by omega⟩
    · rintro ((⟨hx, _⟩ | ⟨i, ⟨hi, hd0⟩, rfl⟩) | ⟨i, ⟨hi, hd0⟩, rfl⟩)
      · exact hx
      · simpa using shift_lt_N3 (k := k) (r := 1) (by omega) hi hd0
      · exact shift_lt_N3 (k := k) (r := 2) (by omega) hi hd0
  have hd01 : Disjoint S0 (S0.image (fun i => i + s)) := by
    simpa using hdisj 0 1 (by omega) (by omega) (by omega)
  have hd012 : Disjoint (S0 ∪ S0.image (fun i => i + s)) (S0.image (fun i => i + 2 * s)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨by simpa using hdisj 0 2 (by omega) (by omega) (by omega),
           by simpa using hdisj 1 2 (by omega) (by omega) (by omega)⟩
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hd012, Finset.sum_union hd01,
    Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_image (fun _ _ _ _ h => by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private def halfSub (k : Idx) (right : Bool) (t : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun j => if j = k then (if right then (1 + t k) / 2 else t k / 2) else t j

private lemma splitHalf_sound (k : Idx) (right : Bool) {P : ℕ}
    (hbound : ∀ i, lane P i ≤ SCALE) :
    (∀ i ≥ N3, lane (splitHalf (getAx k.val) right P) i = 0) ∧
    (∀ i, lane (splitHalf (getAx k.val) right P) i ≤ SCALE) ∧
    (∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) →
      evalP P (halfSub k right t) ≤ evalP (splitHalf (getAx k.val) right P) t) := by
  rw [getAx_eq]
  set ax := mkAxis k.val
  set s := pow3 k.val
  have hs_eq : ax.s = W * s := rfl
  have hk10 : k.val < 10 := k.isLt
  have hlt32 : (1 <<< 32) - 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hlt28 : (1 <<< 28) - 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hm0 : ∀ i, lane ax.m0 i = if i < N3 ∧ dig k.val i = 0 then (1 <<< 32) - 1 else 0 :=
    lane_buildDig0 hk10 hlt32
  have hm1 : ∀ i, lane ax.m1 i = if s ≤ i ∧ i - s < N3 ∧ dig k.val (i - s) = 0 then (1 <<< 32) - 1 else 0 := fun i => by
    change lane (ax.m0 <<< (W * s)) i = _
    rw [lane_shiftLeft, hm0]
    by_cases h : s ≤ i <;> simp [h]
  have hm2 : ∀ i, lane ax.m2 i = if 2 * s ≤ i ∧ i - 2 * s < N3 ∧ dig k.val (i - 2 * s) = 0 then (1 <<< 32) - 1 else 0 := fun i => by
    change lane (ax.m0 <<< (2 * (W * s))) i = _
    rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftLeft, hm0]
    by_cases h : 2 * s ≤ i <;> simp [h]
  have hval0 : ∀ i, lane ax.val0 i = if i < N3 ∧ dig k.val i = 0 then (1 <<< 28) - 1 else 0 :=
    lane_buildDig0 hk10 hlt28
  have hone0 : ∀ i, lane ax.one0 i = if i < N3 ∧ dig k.val i = 0 then 1 else 0 :=
    lane_buildDig0 hk10 (by rw [two_pow_W_eq]; decide)
  have hthree0 : ∀ i, lane ax.three0 i = if i < N3 ∧ dig k.val i = 0 then 3 else 0 :=
    lane_buildDig0 hk10 (by rw [two_pow_W_eq]; decide)
  have hmask_full : ∀ x, x < 2 ^ W → x &&& ((1 <<< 32) - 1) = x := fun x hx => by
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rwa [← W_eq])]
  set b0 := P &&& ax.m0
  set b1 := (P &&& ax.m1) >>> ax.s
  set b2 := (P &&& ax.m2) >>> (2 * ax.s)
  have hb0_l : ∀ i, lane b0 i = if i < N3 ∧ dig k.val i = 0 then lane P i else 0 := fun i => by
    rw [lane_land, hm0 i]; split_ifs
    · exact hmask_full _ (lane_lt P i)
    · simp
  have hb1_l : ∀ i, lane b1 i = if i < N3 ∧ dig k.val i = 0 then lane P (i + s) else 0 := fun i => by
    change lane ((P &&& ax.m1) >>> (W * s)) i = _
    rw [lane_shiftRight, lane_land, hm1 (i + s)]
    simp only [Nat.le_add_left, Nat.add_sub_cancel, true_and]
    split_ifs
    · exact hmask_full _ (lane_lt P (i + s))
    · simp
  have hb2_l : ∀ i, lane b2 i = if i < N3 ∧ dig k.val i = 0 then lane P (i + 2 * s) else 0 := fun i => by
    change lane ((P &&& ax.m2) >>> (2 * (W * s))) i = _
    rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftRight, lane_land, hm2 (i + 2 * s)]
    simp only [Nat.le_add_left, Nat.add_sub_cancel, true_and]
    split_ifs
    · exact hmask_full _ (lane_lt P (i + 2 * s))
    · simp
  have hb0_le : ∀ i, lane b0 i ≤ SCALE := fun i => by rw [hb0_l]; split_ifs; exact hbound _; exact Nat.zero_le _
  have hb1_le : ∀ i, lane b1 i ≤ SCALE := fun i => by rw [hb1_l]; split_ifs; exact hbound _; exact Nat.zero_le _
  have hb2_le : ∀ i, lane b2 i ≤ SCALE := fun i => by rw [hb2_l]; split_ifs; exact hbound _; exact Nat.zero_le _
  have hb1_shl : ∀ i, lane (b1 <<< 1) i = 2 * lane b1 i := fun i => by
    have h := lane_shiftLeft_small (X := b1) (r := 1) (i := i) (by rw [W_eq]; omega)
      (fun j => lt_of_le_of_lt (hb1_le j) (by rw [SCALE_eq, W_eq]; decide))
    rw [h]; ring
  set m012 := ((b0 + (b1 <<< 1) + b2 + ax.three0) >>> 2) &&& ax.val0
  have hsum012_l : ∀ i, lane (b0 + (b1 <<< 1) + b2 + ax.three0) i =
      lane b0 i + 2 * lane b1 i + lane b2 i + lane ax.three0 i := fun i => by
    have h1 : ∀ j, lane b0 j + lane (b1 <<< 1) j < 2 ^ W := fun j => by
      rw [hb1_shl, two_pow_W_eq]; have := hb0_le j; have := hb1_le j; rw [SCALE_eq] at *; omega
    have h2 : ∀ j, lane (b0 + (b1 <<< 1)) j + lane b2 j < 2 ^ W := fun j => by
      rw [lane_add_of_bound h1, hb1_shl, two_pow_W_eq]; have := hb0_le j; have := hb1_le j; have := hb2_le j; rw [SCALE_eq] at *; omega
    have h3 : ∀ j, lane (b0 + (b1 <<< 1) + b2) j + lane ax.three0 j < 2 ^ W := fun j => by
      rw [lane_add_of_bound h2, lane_add_of_bound h1, hb1_shl, hthree0, two_pow_W_eq]
      have := hb0_le j; have := hb1_le j; have := hb2_le j; rw [SCALE_eq] at *; split_ifs <;> omega
    rw [lane_add_of_bound h3, lane_add_of_bound h2, lane_add_of_bound h1, hb1_shl]
  have hm012_l : ∀ i, lane m012 i =
      if i < N3 ∧ dig k.val i = 0 then (lane P i + 2 * lane P (i + s) + lane P (i + 2 * s) + 3) / 4 else 0 := fun i => by
    rw [lane_land, hval0 i]
    by_cases hc : i < N3 ∧ dig k.val i = 0
    · rw [if_pos hc, if_pos hc]
      have hlt28' : lane (b0 + (b1 <<< 1) + b2 + ax.three0) i < 2 ^ 28 := by
        rw [hsum012_l, hb0_l, hb1_l, hb2_l, hthree0]
        have := hbound i; have := hbound (i + s); have := hbound (i + 2 * s)
        rw [SCALE_eq] at *; simp [hc]; omega
      rw [lane_shiftRight_masked (by omega) hlt28', hsum012_l, hb0_l, hb1_l, hb2_l, hthree0]
      simp [hc]
    · rw [if_neg hc, if_neg hc]; simp
  have hm012_le : ∀ i, lane m012 i ≤ SCALE := fun i => by
    rw [hm012_l]; split_ifs
    · have := hbound i; have := hbound (i + s); have := hbound (i + 2 * s); omega
    · exact Nat.zero_le _
  have hdisj_lane : ∀ (A B C : ℕ),
      (∀ i, ¬(i < N3 ∧ dig k.val i = 0) → lane A i = 0 ∧ lane B i = 0 ∧ lane C i = 0) →
      (∀ i, lane A i ≤ SCALE ∧ lane B i ≤ SCALE ∧ lane C i ≤ SCALE) →
      let R := A + (B <<< ax.s) + (C <<< (2 * ax.s))
      (∀ i ≥ N3, lane R i = 0) ∧ (∀ i, lane R i ≤ SCALE) ∧
      (∀ i, i < N3 → dig k.val i = 0 →
        lane R i = lane A i ∧ lane R (i + s) = lane B i ∧ lane R (i + 2 * s) = lane C i) := by
    intro A B C hsupp hle
    have hshB : ∀ i, lane (B <<< ax.s) i = if s ≤ i then lane B (i - s) else 0 := fun i => by
      rw [hs_eq]; exact lane_shiftLeft B s i
    have hshC : ∀ i, lane (C <<< (2 * ax.s)) i = if 2 * s ≤ i then lane C (i - 2 * s) else 0 := fun i => by
      rw [hs_eq, show 2 * (W * s) = W * (2 * s) by ring]; exact lane_shiftLeft C (2 * s) i
    have hdig_sub1 : ∀ i, s ≤ i → dig k.val (i - s) = 0 → dig k.val i = 1 := fun i hsi hd0 => by
      have hi_eq : i = (i - s) + 1 * s := by omega
      rw [hi_eq]; exact dig_add_mul (by omega) hd0
    have hdig_sub2 : ∀ i, 2 * s ≤ i → dig k.val (i - 2 * s) = 0 → dig k.val i = 2 := fun i hsi hd0 => by
      have hi_eq : i = (i - 2 * s) + 2 * s := by omega
      rw [hi_eq]; exact dig_add_mul (by omega) hd0
    have hA0 : ∀ i, dig k.val i ≠ 0 → lane A i = 0 := fun i hne => (hsupp i (fun hc => hne hc.2)).1
    have hB0 : ∀ i, dig k.val i ≠ 1 → lane (B <<< ax.s) i = 0 := fun i hne => by
      rw [hshB i]; split_ifs with hsi
      · by_cases hd : i - s < N3 ∧ dig k.val (i - s) = 0
        · exact (hne (hdig_sub1 i hsi hd.2)).elim
        · exact (hsupp (i - s) hd).2.1
      · rfl
    have hC0 : ∀ i, dig k.val i ≠ 2 → lane (C <<< (2 * ax.s)) i = 0 := fun i hne => by
      rw [hshC i]; split_ifs with hsi
      · by_cases hd : i - 2 * s < N3 ∧ dig k.val (i - 2 * s) = 0
        · exact (hne (hdig_sub2 i hsi hd.2)).elim
        · exact (hsupp (i - 2 * s) hd).2.2
      · rfl
    have hAB_b : ∀ i, lane A i + lane (B <<< ax.s) i < 2 ^ W := fun i => by
      by_cases hd : dig k.val i = 0
      · rw [hB0 i (by omega), Nat.add_zero]; exact lane_lt _ _
      · rw [hA0 i hd, Nat.zero_add]; exact lane_lt _ _
    have hABC_b : ∀ i, lane (A + (B <<< ax.s)) i + lane (C <<< (2 * ax.s)) i < 2 ^ W := fun i => by
      rw [lane_add_of_bound hAB_b i]
      by_cases hd : dig k.val i = 2
      · simp only [hA0 i (by omega), hB0 i (by omega), Nat.zero_add]; exact lane_lt _ _
      · rw [hC0 i hd, Nat.add_zero]
        by_cases hd0 : dig k.val i = 0
        · rw [hB0 i (by omega), Nat.add_zero]; exact lane_lt _ _
        · rw [hA0 i hd0, Nat.zero_add]; exact lane_lt _ _
    have hR_l : ∀ i, lane (A + (B <<< ax.s) + (C <<< (2 * ax.s))) i =
        lane A i + lane (B <<< ax.s) i + lane (C <<< (2 * ax.s)) i := fun i => by
      rw [lane_add_of_bound hABC_b i, lane_add_of_bound hAB_b i]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hR_l i, (hsupp i (fun hc => by omega)).1]
      have hBi : lane (B <<< ax.s) i = 0 := by
        rw [hshB i]; split_ifs with hsi
        · by_cases hd : i - s < N3 ∧ dig k.val (i - s) = 0
          · have := shift_lt_N3 (k := k) (r := 1) (by omega) hd.1 hd.2; omega
          · exact (hsupp (i - s) hd).2.1
        · rfl
      have hCi : lane (C <<< (2 * ax.s)) i = 0 := by
        rw [hshC i]; split_ifs with hsi
        · by_cases hd : i - 2 * s < N3 ∧ dig k.val (i - 2 * s) = 0
          · have := shift_lt_N3 (k := k) (r := 2) (by omega) hd.1 hd.2; omega
          · exact (hsupp (i - 2 * s) hd).2.2
        · rfl
      rw [hBi, hCi]
    · intro i
      rw [hR_l i]
      have hd3 : dig k.val i < 3 := Nat.mod_lt _ (by omega)
      interval_cases hd : dig k.val i
      · simp only [hB0 i (by omega), hC0 i (by omega), Nat.add_zero]; exact (hle i).1
      · simp only [hA0 i (by omega), hC0 i (by omega), Nat.zero_add, Nat.add_zero, hshB i]
        split_ifs; exact (hle _).2.1; exact Nat.zero_le _
      · simp only [hA0 i (by omega), hB0 i (by omega), Nat.zero_add, hshC i]
        split_ifs; exact (hle _).2.2; exact Nat.zero_le _
    · intro i hi hd0
      have hd1 : dig k.val (i + s) = 1 := by simpa using dig_add_mul (k := k.val) (r := 1) (by omega) hd0
      have hd2 : dig k.val (i + 2 * s) = 2 := dig_add_mul (k := k.val) (r := 2) (by omega) hd0
      refine ⟨?_, ?_, ?_⟩
      · simp only [hR_l i, hB0 i (by omega), hC0 i (by omega), Nat.add_zero]
      · simp only [hR_l (i + s), hA0 (i + s) (by omega), hC0 (i + s) (by omega),
          Nat.zero_add, Nat.add_zero, hshB (i + s), if_pos (by omega : s ≤ i + s), Nat.add_sub_cancel]
      · simp only [hR_l (i + 2 * s), hA0 (i + 2 * s) (by omega), hB0 (i + 2 * s) (by omega),
          Nat.zero_add, hshC (i + 2 * s), if_pos (by omega : 2 * s ≤ i + 2 * s), Nat.add_sub_cancel]
  cases right
  · -- LEFT half
    set m01 := ((b0 + b1 + ax.one0) >>> 1) &&& ax.val0
    have hsum01_l : ∀ i, lane (b0 + b1 + ax.one0) i = lane b0 i + lane b1 i + lane ax.one0 i := fun i => by
      have h1 : ∀ j, lane b0 j + lane b1 j < 2 ^ W := fun j => by
        rw [two_pow_W_eq]; have := hb0_le j; have := hb1_le j; rw [SCALE_eq] at *; omega
      have h2 : ∀ j, lane (b0 + b1) j + lane ax.one0 j < 2 ^ W := fun j => by
        rw [lane_add_of_bound h1, hone0, two_pow_W_eq]; have := hb0_le j; have := hb1_le j; rw [SCALE_eq] at *; split_ifs <;> omega
      rw [lane_add_of_bound h2, lane_add_of_bound h1]
    have hm01_l : ∀ i, lane m01 i =
        if i < N3 ∧ dig k.val i = 0 then (lane P i + lane P (i + s) + 1) / 2 else 0 := fun i => by
      rw [lane_land, hval0 i]
      by_cases hc : i < N3 ∧ dig k.val i = 0
      · rw [if_pos hc, if_pos hc]
        have hlt28' : lane (b0 + b1 + ax.one0) i < 2 ^ 28 := by
          rw [hsum01_l, hb0_l, hb1_l, hone0]; have := hbound i; have := hbound (i + s)
          rw [SCALE_eq] at *; simp [hc]; omega
        rw [lane_shiftRight_masked (by omega) hlt28', hsum01_l, hb0_l, hb1_l, hone0]; simp [hc]
      · rw [if_neg hc, if_neg hc]; simp
    have hm01_le : ∀ i, lane m01 i ≤ SCALE := fun i => by
      rw [hm01_l]; split_ifs
      · have := hbound i; have := hbound (i + s); omega
      · exact Nat.zero_le _
    obtain ⟨hzR, hbR, hlR⟩ := hdisj_lane b0 m01 m012
      (fun i hc => ⟨by rw [hb0_l, if_neg hc], by rw [hm01_l, if_neg hc], by rw [hm012_l, if_neg hc]⟩)
      (fun i => ⟨hb0_le i, hm01_le i, hm012_le i⟩)
    refine ⟨hzR, hbR, fun t ht => ?_⟩
    unfold evalP
    rw [sum_range_N3_by_axis k, sum_range_N3_by_axis k]
    apply Finset.sum_le_sum
    intro idx hidx
    obtain ⟨hilt_m, hd0⟩ := Finset.mem_filter.mp hidx
    have hilt : idx < N3 := Finset.mem_range.mp hilt_m
    have hL := B10_split_axis k idx hd0 (halfSub k false t)
    have hR := B10_split_axis k idx hd0 t
    have hother : ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (halfSub k false t j) =
        ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j) :=
      Finset.prod_congr rfl fun j hj => by simp [halfSub, (Finset.mem_erase.mp hj).1]
    have hother_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j) :=
      Finset.prod_nonneg fun j _ => bern2_nonneg _ (ht j).1 (ht j).2
    obtain ⟨hR0, hR1, hR2⟩ := hlR idx hilt hd0
    change _ ≤ (lane (b0 + (m01 <<< ax.s) + (m012 <<< (2 * ax.s))) idx : ℝ) * B10 idx t +
      (lane (b0 + (m01 <<< ax.s) + (m012 <<< (2 * ax.s))) (idx + s) : ℝ) * B10 (idx + s) t +
      (lane (b0 + (m01 <<< ax.s) + (m012 <<< (2 * ax.s))) (idx + 2 * s) : ℝ) * B10 (idx + 2 * s) t
    rw [hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2, hother, hR0, hR1, hR2,
      hb0_l idx, hm01_l idx, hm012_l idx, if_pos ⟨hilt, hd0⟩, if_pos ⟨hilt, hd0⟩, if_pos ⟨hilt, hd0⟩]
    have htk : halfSub k false t k = t k / 2 := by simp [halfSub]
    rw [htk]
    have hle1 : ((lane P idx : ℝ) + (lane P (idx + s) : ℝ)) / 2 ≤
        (((lane P idx + lane P (idx + s) + 1) / 2 : ℕ) : ℝ) := by
      have hnat : lane P idx + lane P (idx + s) ≤ 2 * ((lane P idx + lane P (idx + s) + 1) / 2) := by omega
      have hreal : (lane P idx : ℝ) + (lane P (idx + s) : ℝ) ≤
          2 * (((lane P idx + lane P (idx + s) + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hle2 : ((lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 4 ≤
        (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) := by
      have hnat : lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) ≤
          4 * ((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4) := by omega
      have hreal : (lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ) ≤
          4 * (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hb1_nn : 0 ≤ bern2 1 (t k) := bern2_nonneg 1 (ht k).1 (ht k).2
    have hb2_nn : 0 ≤ bern2 2 (t k) := bern2_nonneg 2 (ht k).1 (ht k).2
    have hid : (lane P idx : ℝ) * bern2 0 (t k / 2) + (lane P (idx + s) : ℝ) * bern2 1 (t k / 2) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 (t k / 2) =
        (lane P idx : ℝ) * bern2 0 (t k) +
        (((lane P idx : ℝ) + (lane P (idx + s) : ℝ)) / 2) * bern2 1 (t k) +
        (((lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 4) * bern2 2 (t k) := by
      simp only [bern2]; ring
    have hstep : (lane P idx : ℝ) * bern2 0 (t k / 2) + (lane P (idx + s) : ℝ) * bern2 1 (t k / 2) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 (t k / 2) ≤
        (lane P idx : ℝ) * bern2 0 (t k) +
        (((lane P idx + lane P (idx + s) + 1) / 2 : ℕ) : ℝ) * bern2 1 (t k) +
        (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) * bern2 2 (t k) := by
      rw [hid]; nlinarith
    nlinarith
  · -- RIGHT half
    set m12 := ((b1 + b2 + ax.one0) >>> 1) &&& ax.val0
    have hsum12_l : ∀ i, lane (b1 + b2 + ax.one0) i = lane b1 i + lane b2 i + lane ax.one0 i := fun i => by
      have h1 : ∀ j, lane b1 j + lane b2 j < 2 ^ W := fun j => by
        rw [two_pow_W_eq]; have := hb1_le j; have := hb2_le j; rw [SCALE_eq] at *; omega
      have h2 : ∀ j, lane (b1 + b2) j + lane ax.one0 j < 2 ^ W := fun j => by
        rw [lane_add_of_bound h1, hone0, two_pow_W_eq]; have := hb1_le j; have := hb2_le j; rw [SCALE_eq] at *; split_ifs <;> omega
      rw [lane_add_of_bound h2, lane_add_of_bound h1]
    have hm12_l : ∀ i, lane m12 i =
        if i < N3 ∧ dig k.val i = 0 then (lane P (i + s) + lane P (i + 2 * s) + 1) / 2 else 0 := fun i => by
      rw [lane_land, hval0 i]
      by_cases hc : i < N3 ∧ dig k.val i = 0
      · rw [if_pos hc, if_pos hc]
        have hlt28' : lane (b1 + b2 + ax.one0) i < 2 ^ 28 := by
          rw [hsum12_l, hb1_l, hb2_l, hone0]; have := hbound (i + s); have := hbound (i + 2 * s)
          rw [SCALE_eq] at *; simp [hc]; omega
        rw [lane_shiftRight_masked (by omega) hlt28', hsum12_l, hb1_l, hb2_l, hone0]; simp [hc]
      · rw [if_neg hc, if_neg hc]; simp
    have hm12_le : ∀ i, lane m12 i ≤ SCALE := fun i => by
      rw [hm12_l]; split_ifs
      · have := hbound (i + s); have := hbound (i + 2 * s); omega
      · exact Nat.zero_le _
    obtain ⟨hzR, hbR, hlR⟩ := hdisj_lane m012 m12 b2
      (fun i hc => ⟨by rw [hm012_l, if_neg hc], by rw [hm12_l, if_neg hc], by rw [hb2_l, if_neg hc]⟩)
      (fun i => ⟨hm012_le i, hm12_le i, hb2_le i⟩)
    refine ⟨hzR, hbR, fun t ht => ?_⟩
    unfold evalP
    rw [sum_range_N3_by_axis k, sum_range_N3_by_axis k]
    apply Finset.sum_le_sum
    intro idx hidx
    obtain ⟨hilt_m, hd0⟩ := Finset.mem_filter.mp hidx
    have hilt : idx < N3 := Finset.mem_range.mp hilt_m
    have hL := B10_split_axis k idx hd0 (halfSub k true t)
    have hR := B10_split_axis k idx hd0 t
    have hother : ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (halfSub k true t j) =
        ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j) :=
      Finset.prod_congr rfl fun j hj => by simp [halfSub, (Finset.mem_erase.mp hj).1]
    have hother_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j) :=
      Finset.prod_nonneg fun j _ => bern2_nonneg _ (ht j).1 (ht j).2
    obtain ⟨hR0, hR1, hR2⟩ := hlR idx hilt hd0
    change _ ≤ (lane (m012 + (m12 <<< ax.s) + (b2 <<< (2 * ax.s))) idx : ℝ) * B10 idx t +
      (lane (m012 + (m12 <<< ax.s) + (b2 <<< (2 * ax.s))) (idx + s) : ℝ) * B10 (idx + s) t +
      (lane (m012 + (m12 <<< ax.s) + (b2 <<< (2 * ax.s))) (idx + 2 * s) : ℝ) * B10 (idx + 2 * s) t
    rw [hL.1, hL.2.1, hL.2.2, hR.1, hR.2.1, hR.2.2, hother, hR0, hR1, hR2,
      hm012_l idx, hm12_l idx, hb2_l idx, if_pos ⟨hilt, hd0⟩, if_pos ⟨hilt, hd0⟩, if_pos ⟨hilt, hd0⟩]
    have htk : halfSub k true t k = (1 + t k) / 2 := by simp [halfSub]
    rw [htk]
    have hle1 : ((lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 2 ≤
        (((lane P (idx + s) + lane P (idx + 2 * s) + 1) / 2 : ℕ) : ℝ) := by
      have hnat : lane P (idx + s) + lane P (idx + 2 * s) ≤ 2 * ((lane P (idx + s) + lane P (idx + 2 * s) + 1) / 2) := by omega
      have hreal : (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ) ≤
          2 * (((lane P (idx + s) + lane P (idx + 2 * s) + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hle2 : ((lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 4 ≤
        (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) := by
      have hnat : lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) ≤
          4 * ((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4) := by omega
      have hreal : (lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ) ≤
          4 * (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hb0_nn : 0 ≤ bern2 0 (t k) := bern2_nonneg 0 (ht k).1 (ht k).2
    have hb1_nn : 0 ≤ bern2 1 (t k) := bern2_nonneg 1 (ht k).1 (ht k).2
    have hid : (lane P idx : ℝ) * bern2 0 ((1 + t k) / 2) + (lane P (idx + s) : ℝ) * bern2 1 ((1 + t k) / 2) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 ((1 + t k) / 2) =
        (((lane P idx : ℝ) + 2 * (lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 4) * bern2 0 (t k) +
        (((lane P (idx + s) : ℝ) + (lane P (idx + 2 * s) : ℝ)) / 2) * bern2 1 (t k) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 (t k) := by
      simp only [bern2]; ring
    have hstep : (lane P idx : ℝ) * bern2 0 ((1 + t k) / 2) + (lane P (idx + s) : ℝ) * bern2 1 ((1 + t k) / 2) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 ((1 + t k) / 2) ≤
        (((lane P idx + 2 * lane P (idx + s) + lane P (idx + 2 * s) + 3) / 4 : ℕ) : ℝ) * bern2 0 (t k) +
        (((lane P (idx + s) + lane P (idx + 2 * s) + 1) / 2 : ℕ) : ℝ) * bern2 1 (t k) +
        (lane P (idx + 2 * s) : ℝ) * bern2 2 (t k) := by
      rw [hid]; nlinarith
    nlinarith

private lemma safe3_of_mask {X : ℕ} (hz : ∀ i ≥ N3, lane X i = 0)
    (hm : (X &&& ALL_TOP3) == 0) : ∀ i, lane X i < 2 ^ 29 := by
  intro i
  by_cases hi : i < N3
  · have h0 : lane (X &&& ALL_TOP3) i = 0 := by
      have heq : X &&& ALL_TOP3 = 0 := beq_iff_eq.mp hm
      rw [heq, lane_zero]
    unfold ALL_TOP3 at h0
    rw [lane_land, lane_buildAll (by rw [two_pow_W_eq]; decide), if_pos hi] at h0
    have hbits : ∀ b, 29 ≤ b → (lane X i).testBit b = false := fun b hb => by
      by_cases hbW : b < W
      · have ht := congrArg (fun n => n.testBit b) h0
        rw [Nat.testBit_and, Nat.zero_testBit] at ht
        have htop : (0x7 <<< 29 : ℕ).testBit b = true := by
          rw [W_eq] at hbW; interval_cases b <;> decide
        rw [htop, Bool.and_true] at ht; exact ht
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt X i)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    by_contra! hge
    have hpos : lane X i ≠ 0 := by omega
    have htop := Nat.testBit_log2 hpos
    have hlog : 29 ≤ Nat.log2 (lane X i) := by
      by_contra! hlt
      have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (lane X i)
      rw [← Nat.log2_eq_log_two] at h1
      have h2 : 2 ^ (Nat.log2 (lane X i) + 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hbits _ hlog] at htop; exact absurd htop (by decide)
  · rw [hz i (by omega)]; decide

private lemma sosAxis_sound (k : Idx) {D : ℕ}
    (hzero : ∀ i ≥ N3, lane D i = 0) (hbound : ∀ i, lane D i < 2 ^ 29) :
    (∀ i ≥ N3, lane (sosAxis (getAx k.val) D) i = 0) ∧
    (∀ i, lane (sosAxis (getAx k.val) D) i < 2 ^ 29) ∧
    (∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) →
      evalD (sosAxis (getAx k.val) D) t ≤ evalD D t) := by
  rw [getAx_eq]
  unfold sosAxis
  set ax := mkAxis k.val
  set s := pow3 k.val
  have hs_eq : ax.s = W * s := rfl
  have hk10 : k.val < 10 := k.isLt
  set lam := swarMin ax (swarSubClamp ax ax.bias0 ((D &&& ax.m1) >>> ax.s))
    (swarMin ax (swarSubClamp ax (D &&& ax.m0) ax.bias0) (swarSubClamp ax ((D &&& ax.m2) >>> (2 * ax.s)) ax.bias0)) &&& ax.safe0
  set dplus := D + (lam <<< ax.s)
  set sub := lam + (lam <<< (2 * ax.s))
  set dnew := dplus - sub
  by_cases hguard : ((dnew &&& ALL_TOP3) == 0 && (dnew + sub == dplus)) = true
  · rw [if_pos hguard]
    simp only [Bool.and_eq_true, beq_iff_eq] at hguard
    obtain ⟨htop3, heq_add⟩ := hguard
    have hsafe0 : ∀ i, lane ax.safe0 i = if i < N3 ∧ dig k.val i = 0 then (1 <<< 28) - 1 else 0 :=
      lane_buildDig0 hk10 (by rw [two_pow_W_eq]; decide)
    have hlam_zero : ∀ i, ¬(i < N3 ∧ dig k.val i = 0) → lane lam i = 0 := fun i hc => by
      change lane (_ &&& ax.safe0) i = 0
      rw [lane_land, hsafe0 i, if_neg hc]; simp
    have hlam_lt : ∀ i, lane lam i < 2 ^ 28 := fun i => by
      change lane (_ &&& ax.safe0) i < 2 ^ 28
      rw [lane_land, hsafe0 i]
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by positivity)
      · simp
    have hlam1_l : ∀ i, lane (lam <<< ax.s) i = if s ≤ i then lane lam (i - s) else 0 := fun i => by
      rw [hs_eq]; exact lane_shiftLeft lam s i
    have hlam2_l : ∀ i, lane (lam <<< (2 * ax.s)) i = if 2 * s ≤ i then lane lam (i - 2 * s) else 0 := fun i => by
      rw [hs_eq, show 2 * (W * s) = W * (2 * s) by ring]; exact lane_shiftLeft lam (2 * s) i
    have hlam1_zero : ∀ i ≥ N3, lane (lam <<< ax.s) i = 0 := fun i hi => by
      rw [hlam1_l i]; split_ifs with hsi
      · by_cases hd : i - s < N3 ∧ dig k.val (i - s) = 0
        · have := shift_lt_N3 (k := k) (r := 1) (by omega) hd.1 hd.2; omega
        · exact hlam_zero (i - s) hd
      · rfl
    have hlam2_zero : ∀ i ≥ N3, lane (lam <<< (2 * ax.s)) i = 0 := fun i hi => by
      rw [hlam2_l i]; split_ifs with hsi
      · by_cases hd : i - 2 * s < N3 ∧ dig k.val (i - 2 * s) = 0
        · have := shift_lt_N3 (k := k) (r := 2) (by omega) hd.1 hd.2; omega
        · exact hlam_zero (i - 2 * s) hd
      · rfl
    have hdp_b : ∀ i, lane D i + lane (lam <<< ax.s) i < 2 ^ W := fun i => by
      have h1 := hbound i
      have h2 : lane (lam <<< ax.s) i < 2 ^ 28 := by rw [hlam1_l i]; split_ifs; exact hlam_lt _; decide
      rw [two_pow_W_eq]; omega
    have hdp_l : ∀ i, lane dplus i = lane D i + lane (lam <<< ax.s) i := lane_add_of_bound hdp_b
    have hdp_zero : ∀ i ≥ N3, lane dplus i = 0 := fun i hi => by
      rw [hdp_l i, hzero i hi, hlam1_zero i hi]
    have hdp_lt_top : dplus < 2 ^ (W * N3) := by
      by_contra! hge
      have hpos : dplus ≠ 0 := by
        have : 0 < 2 ^ (W * N3) := by positivity
        omega
      have htop := Nat.testBit_log2 hpos
      have hlog : W * N3 ≤ Nat.log2 dplus := by
        by_contra! hlt
        have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) dplus
        rw [← Nat.log2_eq_log_two] at h1
        have h2 : 2 ^ (Nat.log2 dplus + 1) ≤ 2 ^ (W * N3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      let idx := Nat.log2 dplus / W
      let rem := Nat.log2 dplus % W
      have hWpos : 0 < W := by rw [W_eq]; omega
      have hidx : N3 ≤ idx := (Nat.le_div_iff_mul_le hWpos).mpr (by rw [Nat.mul_comm]; exact hlog)
      have hrem : rem < W := Nat.mod_lt _ hWpos
      have hbit := lane_testBit dplus idx rem
      have hdiv_eq : W * idx + rem = Nat.log2 dplus := Nat.div_add_mod _ _
      rw [hdp_zero idx hidx, Nat.zero_testBit, hdiv_eq, htop] at hbit
      simp only [hrem, decide_true, Bool.true_and] at hbit
      exact absurd hbit (by decide)
    have hdnew_lt_top : dnew < 2 ^ (W * N3) := lt_of_le_of_lt (Nat.sub_le dplus sub) hdp_lt_top
    have hdnew_zero : ∀ i ≥ N3, lane dnew i = 0 := fun i hi => by
      rw [lane_eq_div_mod]
      have hlt : dnew < 2 ^ (W * i) := lt_of_lt_of_le hdnew_lt_top
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left W hi))
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    have hdnew_b : ∀ i, lane dnew i < 2 ^ 29 := safe3_of_mask hdnew_zero (beq_iff_eq.mpr htop3)
    have hsub_b : ∀ i, lane lam i + lane (lam <<< (2 * ax.s)) i < 2 ^ 29 := fun i => by
      have h1 := hlam_lt i
      have h2 : lane (lam <<< (2 * ax.s)) i < 2 ^ 28 := by rw [hlam2_l i]; split_ifs; exact hlam_lt _; decide
      omega
    have hsub_l : ∀ i, lane sub i = lane lam i + lane (lam <<< (2 * ax.s)) i :=
      lane_add_of_bound fun i => lt_trans (hsub_b i) (by rw [two_pow_W_eq]; decide)
    have hadd_b : ∀ i, lane dnew i + lane sub i < 2 ^ W := fun i => by
      have h1 := hdnew_b i; have h2 := hsub_b i; rw [hsub_l i, two_pow_W_eq]; omega
    have hlane_eq : ∀ i, lane dnew i + lane lam i + lane (lam <<< (2 * ax.s)) i =
        lane D i + lane (lam <<< ax.s) i := fun i => by
      have h1 := congrArg (fun X => lane X i) heq_add
      rw [lane_add_of_bound hadd_b i, hsub_l i, hdp_l i] at h1
      omega
    refine ⟨hdnew_zero, hdnew_b, fun t ht => ?_⟩
    unfold evalD
    rw [sum_range_N3_by_axis k, sum_range_N3_by_axis k]
    apply Finset.sum_le_sum
    intro idx hidx
    obtain ⟨hilt, hd0⟩ := Finset.mem_filter.mp hidx
    have hB := B10_split_axis k idx hd0 t
    have hother_nn : 0 ≤ ∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j) :=
      Finset.prod_nonneg fun j _ => bern2_nonneg _ (ht j).1 (ht j).2
    have hdig1 : dig k.val (idx + s) = 1 := by simpa using dig_add_mul (k := k.val) (r := 1) (by omega) hd0
    have hdig2 : dig k.val (idx + 2 * s) = 2 := dig_add_mul (k := k.val) (r := 2) (by omega) hd0
    have he0 := hlane_eq idx
    have he1 := hlane_eq (idx + s)
    have he2 := hlane_eq (idx + 2 * s)
    have h1_idx : lane (lam <<< ax.s) idx = 0 := by
      rw [hlam1_l idx]; split_ifs with hsi
      · apply hlam_zero; intro hc
        have : dig k.val idx = 1 := by
          rw [show idx = (idx - s) + 1 * s by omega]; exact dig_add_mul (by omega) hc.2
        omega
      · rfl
    have h2_idx : lane (lam <<< (2 * ax.s)) idx = 0 := by
      rw [hlam2_l idx]; split_ifs with hsi
      · apply hlam_zero; intro hc
        have : dig k.val idx = 2 := by
          rw [show idx = (idx - 2 * s) + 2 * s by omega]; exact dig_add_mul (by omega) hc.2
        omega
      · rfl
    have h0_s : lane lam (idx + s) = 0 := hlam_zero _ (fun hc => by omega)
    have h1_s : lane (lam <<< ax.s) (idx + s) = lane lam idx := by
      rw [hlam1_l, if_pos (by omega), Nat.add_sub_cancel]
    have h2_s : lane (lam <<< (2 * ax.s)) (idx + s) = 0 := by
      rw [hlam2_l]; split_ifs with hsi
      · apply hlam_zero; intro hc
        have : dig k.val (idx + s) = 2 := by
          rw [show idx + s = (idx + s - 2 * s) + 2 * s by omega]; exact dig_add_mul (by omega) hc.2
        omega
      · rfl
    have h0_2s : lane lam (idx + 2 * s) = 0 := hlam_zero _ (fun hc => by omega)
    have h1_2s : lane (lam <<< ax.s) (idx + 2 * s) = 0 := by
      rw [hlam1_l]; split_ifs with hsi
      · apply hlam_zero; intro hc
        have : dig k.val (idx + 2 * s) = 1 := by
          rw [show idx + 2 * s = (idx + 2 * s - s) + 1 * s by omega]; exact dig_add_mul (by omega) hc.2
        omega
      · rfl
    have h2_2s : lane (lam <<< (2 * ax.s)) (idx + 2 * s) = lane lam idx := by
      rw [hlam2_l, if_pos (by omega), Nat.add_sub_cancel]
    rw [h1_idx, h2_idx] at he0
    rw [h0_s, h1_s, h2_s] at he1
    rw [h0_2s, h1_2s, h2_2s] at he2
    have hr0 : (lane D idx : ℝ) = (lane dnew idx : ℝ) + (lane lam idx : ℝ) := by exact_mod_cast he0.symm
    have hr1 : (lane D (idx + s) : ℝ) = (lane dnew (idx + s) : ℝ) - (lane lam idx : ℝ) := by
      have : (lane dnew (idx + s) : ℝ) = (lane D (idx + s) : ℝ) + (lane lam idx : ℝ) := by exact_mod_cast he1
      linarith
    have hr2 : (lane D (idx + 2 * s) : ℝ) = (lane dnew (idx + 2 * s) : ℝ) + (lane lam idx : ℝ) := by
      have : (lane dnew (idx + 2 * s) : ℝ) + (lane lam idx : ℝ) = (lane D (idx + 2 * s) : ℝ) := by exact_mod_cast he2
      linarith
    rw [hB.1, hB.2.1, hB.2.2, hr0, hr1, hr2]
    have hsq : bern2 0 (t k) - bern2 1 (t k) + bern2 2 (t k) = (1 - 2 * t k) ^ 2 := by simp only [bern2]; ring
    have hlam_nn : (0 : ℝ) ≤ (lane lam idx : ℝ) := Nat.cast_nonneg _
    have hsq_nn : 0 ≤ (1 - 2 * t k) ^ 2 := sq_nonneg _
    have hdiff :
        (((lane dnew idx : ℝ) + (lane lam idx : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 0 (t k)) +
         ((lane dnew (idx + s) : ℝ) - (lane lam idx : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 1 (t k)) +
         ((lane dnew (idx + 2 * s) : ℝ) + (lane lam idx : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 2 (t k))) -
        (((lane dnew idx : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 0 (t k)) +
         ((lane dnew (idx + s) : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 1 (t k)) +
         ((lane dnew (idx + 2 * s) : ℝ) - (BIAS : ℝ)) *
            ((∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * bern2 2 (t k))) =
        (lane lam idx : ℝ) * (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * (1 - 2 * t k) ^ 2 := by
      rw [← hsq]; ring
    have hpos : 0 ≤ (lane lam idx : ℝ) * (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val idx) (t j)) * (1 - 2 * t k) ^ 2 :=
      mul_nonneg (mul_nonneg hlam_nn hother_nn) hsq_nn
    linarith
  · rw [if_neg hguard]
    exact ⟨hzero, hbound, fun _ _ => le_refl _⟩

private lemma sosApply_sound (mask : ℕ) {D : ℕ}
    (hzero : ∀ i ≥ N3, lane D i = 0) (hbound : ∀ i, lane D i < 2 ^ 29) :
    (∀ i ≥ N3, lane (sosApply mask D) i = 0) ∧
    (∀ i, lane (sosApply mask D) i < 2 ^ 29) ∧
    (∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → evalD (sosApply mask D) t ≤ evalD D t) := by
  have step (k : Idx) {X : ℕ} (hz : ∀ i ≥ N3, lane X i = 0) (hb : ∀ i, lane X i < 2 ^ 29) :
      let Y := if mask.testBit k.val then sosAxis (getAx k.val) X else X
      (∀ i ≥ N3, lane Y i = 0) ∧ (∀ i, lane Y i < 2 ^ 29) ∧
      (∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → evalD Y t ≤ evalD X t) := by
    dsimp only; split_ifs
    · exact sosAxis_sound k hz hb
    · exact ⟨hz, hb, fun _ _ => le_refl _⟩
  obtain ⟨z0, b0, e0⟩ := step 0 hzero hbound
  obtain ⟨z1, b1, e1⟩ := step 1 z0 b0
  obtain ⟨z2, b2, e2⟩ := step 2 z1 b1
  obtain ⟨z3, b3, e3⟩ := step 3 z2 b2
  obtain ⟨z4, b4, e4⟩ := step 4 z3 b3
  obtain ⟨z5, b5, e5⟩ := step 5 z4 b4
  obtain ⟨z6, b6, e6⟩ := step 6 z5 b5
  obtain ⟨z7, b7, e7⟩ := step 7 z6 b6
  obtain ⟨z8, b8, e8⟩ := step 8 z7 b7
  obtain ⟨z9, b9, e9⟩ := step 9 z8 b8
  exact ⟨z9, b9, fun t ht => (e9 t ht).trans ((e8 t ht).trans ((e7 t ht).trans ((e6 t ht).trans
    ((e5 t ht).trans ((e4 t ht).trans ((e3 t ht).trans ((e2 t ht).trans
      ((e1 t ht).trans (e0 t ht)))))))))⟩

private lemma lane_sub_of_le_aux : ∀ (n : ℕ) (A B : ℕ),
    (∀ i ≥ n, lane A i = 0) → (∀ i ≥ n, lane B i = 0) →
    (∀ i, lane B i ≤ lane A i) →
    B ≤ A ∧ ∀ i, lane (A - B) i = lane A i - lane B i
  | 0, A, B, hA, hB, _ => by
    have hzero_of : ∀ X, (∀ i, lane X i = 0) → X = 0 := fun X hX => by
      apply Nat.eq_of_testBit_eq; intro k
      have := lane_testBit X (k / W) (k % W)
      have hltW : k % W < W := Nat.mod_lt _ (by rw [W_eq]; omega)
      rw [hX _, Nat.zero_testBit] at this
      simp only [hltW, decide_true, Bool.true_and, Nat.div_add_mod] at this
      rw [Nat.zero_testBit]; exact this.symm
    have hA0 : A = 0 := hzero_of A fun i => hA i (Nat.zero_le _)
    have hB0 : B = 0 := hzero_of B fun i => hB i (Nat.zero_le _)
    subst hA0; subst hB0; simp [lane_zero]
  | n + 1, A, B, hA, hB, hle => by
    have hstep : ∀ Z k, lane (Z / 2 ^ W) k = lane Z (k + 1) := fun Z k => by
      rw [lane_eq_div_mod, lane_eq_div_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show W * (k + 1) = W + W * k by ring]
    obtain ⟨hq_le, hq_lane⟩ := lane_sub_of_le_aux n (A / 2 ^ W) (B / 2 ^ W)
      (fun i hi => by rw [hstep]; exact hA (i + 1) (by omega))
      (fun i hi => by rw [hstep]; exact hB (i + 1) (by omega))
      (fun i => by rw [hstep, hstep]; exact hle (i + 1))
    have h0 : B % 2 ^ W ≤ A % 2 ^ W := by
      have := hle 0; simp only [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this; exact this
    have hA_eq := (Nat.div_add_mod A (2 ^ W)).symm
    have hB_eq := (Nat.div_add_mod B (2 ^ W)).symm
    have hmul_le := Nat.mul_le_mul_left (2 ^ W) hq_le
    have hBA : B ≤ A := by omega
    have hsub_eq : A - B = 2 ^ W * (A / 2 ^ W - B / 2 ^ W) + (A % 2 ^ W - B % 2 ^ W) := by
      have hmul : 2 ^ W * (A / 2 ^ W - B / 2 ^ W) = 2 ^ W * (A / 2 ^ W) - 2 ^ W * (B / 2 ^ W) :=
        Nat.mul_sub_left_distrib _ _ _
      omega
    have hr_lt : A % 2 ^ W - B % 2 ^ W < 2 ^ W := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity))
    refine ⟨hBA, fun i => ?_⟩
    cases i with
    | zero =>
      simp only [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    | succ k =>
      rw [← hstep (A - B) k, ← hstep A k, ← hstep B k]
      have hdiv_sub : (A - B) / 2 ^ W = A / 2 ^ W - B / 2 ^ W := by
        rw [hsub_eq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
      rw [hdiv_sub]
      exact hq_lane k

private lemma leafCheck_sound {sosMask P : ℕ}
    (hzero : ∀ i ≥ N3, lane P i = 0) (hbound : ∀ i, lane P i ≤ SCALE)
    (hok : leafCheck sosMask P = true) :
    ∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → evalP P t ≤ (THRESH : ℝ) := by
  have hBT_l : ∀ i, lane ALL_BT i = if i < N3 then BIAS + THRESH else 0 :=
    lane_buildAll (by rw [BIAS_eq, THRESH_eq, two_pow_W_eq]; decide)
  obtain ⟨_, hD0_l⟩ := lane_sub_of_le_aux N3 ALL_BT P
    (fun i hi => by rw [hBT_l i, if_neg (by omega)]) hzero
    (fun i => by
      rw [hBT_l i]; by_cases hi : i < N3
      · rw [if_pos hi]; have := hbound i; rw [SCALE_eq] at this; rw [BIAS_eq, THRESH_eq]; omega
      · rw [if_neg hi, hzero i (by omega)])
  have hD0_zero : ∀ i ≥ N3, lane (ALL_BT - P) i = 0 := fun i hi => by
    rw [hD0_l i, hBT_l i, if_neg (by omega), hzero i hi]
  have hD0_bound : ∀ i, lane (ALL_BT - P) i < 2 ^ 29 := fun i => by
    rw [hD0_l i, hBT_l i]; split_ifs
    · rw [BIAS_eq, THRESH_eq]; omega
    · omega
  obtain ⟨_, _, hD_le⟩ := sosApply_sound sosMask hD0_zero hD0_bound
  set D := sosApply sosMask (ALL_BT - P)
  have hchk : D &&& ALL_TOP4 = ALL_BIT28 := beq_iff_eq.mp hok
  have hD_ge_bias : ∀ i < N3, BIAS ≤ lane D i := fun i hi => by
    have hli := congrArg (fun X => lane X i) hchk
    unfold ALL_TOP4 ALL_BIT28 at hli
    rw [lane_land, lane_buildAll (by rw [two_pow_W_eq]; decide),
      lane_buildAll (by rw [two_pow_W_eq]; decide), if_pos hi, if_pos hi] at hli
    have hbit28 : (lane D i).testBit 28 = true := by
      have ht := congrArg (fun n => n.testBit 28) hli
      rw [Nat.testBit_and] at ht
      have h1 : (0xF <<< 28 : ℕ).testBit 28 = true := by decide
      have h2 : (1 <<< 28 : ℕ).testBit 28 = true := by decide
      rw [h1, h2, Bool.and_true] at ht; exact ht
    by_contra! hlt
    have h0 : (lane D i).testBit 28 = false :=
      Nat.testBit_lt_two_pow (by rw [BIAS_eq] at hlt; omega)
    rw [h0] at hbit28; exact absurd hbit28 (by decide)
  intro t ht
  have hD_nn : 0 ≤ evalD D t := by
    unfold evalD
    apply Finset.sum_nonneg
    intro idx hidx
    have hge : (BIAS : ℝ) ≤ (lane D idx : ℝ) := by exact_mod_cast hD_ge_bias idx (Finset.mem_range.mp hidx)
    exact mul_nonneg (by linarith) (B10_nonneg idx ht)
  have hD0_nn : 0 ≤ evalD (ALL_BT - P) t := hD_nn.trans (hD_le t ht)
  have hD0_eval : evalD (ALL_BT - P) t = (THRESH : ℝ) - evalP P t := by
    unfold evalD evalP
    have hsum_term : ∀ idx ∈ Finset.range N3,
        ((lane (ALL_BT - P) idx : ℝ) - (BIAS : ℝ)) * B10 idx t =
        (THRESH : ℝ) * B10 idx t - (lane P idx : ℝ) * B10 idx t := fun idx hidx => by
      have hilt := Finset.mem_range.mp hidx
      rw [hD0_l idx, hBT_l idx, if_pos hilt]
      have hPle : lane P idx ≤ BIAS + THRESH := by
        have := hbound idx; rw [SCALE_eq] at this; rw [BIAS_eq, THRESH_eq]; omega
      have hcast : ((BIAS + THRESH - lane P idx : ℕ) : ℝ) = (BIAS : ℝ) + (THRESH : ℝ) - (lane P idx : ℝ) := by
        rw [Nat.cast_sub hPle, Nat.cast_add]
      rw [hcast]; ring
    rw [Finset.sum_congr rfl hsum_term, Finset.sum_sub_distrib, ← Finset.mul_sum, B10_sum t, mul_one]
  linarith

/-! ## 5. Dyadic Box Tree Soundness & Final Bound Theorem -/

def loBox (B : DBox) (k : Idx) : ℝ := ((B k).1 : ℝ) / (2 : ℝ) ^ (B k).2
def hiBox (B : DBox) (k : Idx) : ℝ := (((B k).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (B k).2

def BoxValid (B : DBox) : Prop := ∀ k, (B k).1 < 2 ^ (B k).2

def InBox (B : DBox) (q : Fin 10 → ℝ) : Prop :=
  ∀ k, loBox B k ≤ q k ∧ (if (B k).1 + 1 < 2 ^ (B k).2 then q k < hiBox B k else q k ≤ hiBox B k)

def localCoord (B : DBox) (q : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun k => (q k - loBox B k) * (2 : ℝ) ^ (B k).2

private lemma inBox_le_hi {B : DBox} {q : Fin 10 → ℝ} (h : InBox B q) (k : Idx) :
    q k ≤ hiBox B k := by
  have hk := (h k).2; split_ifs at hk; exact hk.le; exact hk

private lemma localCoord_unit {B : DBox} {q : Fin 10 → ℝ} (h : InBox B q) (k : Idx) :
    0 ≤ localCoord B q k ∧ localCoord B q k ≤ 1 := by
  have hlo := (h k).1
  have hhi := inBox_le_hi h k
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (B k).2 := by positivity
  unfold localCoord loBox hiBox at *
  constructor
  · exact mul_nonneg (by linarith) h2pos.le
  · have hdiff : q k - ((B k).1 : ℝ) / (2 : ℝ) ^ (B k).2 ≤ 1 / (2 : ℝ) ^ (B k).2 := by
      have : (((B k).1 + 1 : ℕ) : ℝ) = ((B k).1 : ℝ) + 1 := by push_cast; ring
      rw [this, add_div] at hhi; linarith
    have := mul_le_mul_of_nonneg_right hdiff h2pos.le
    rwa [div_mul_cancel₀ _ h2pos.ne'] at this

private lemma ordDead_sound {B : DBox} {q : Fin 10 → ℝ} (hv : BoxValid B) (hq : InBox B q)
    {u l : Idx} (hdead : ordDead B u l = true) (hord : q u ≤ q l) : False := by
  unfold ordDead at hdead
  have hnat : ((B l).1 + 1) * 2 ^ (B u).2 ≤ (B u).1 * 2 ^ (B l).2 := by
    simpa [Nat.shiftLeft_eq] using hdead
  have hreal : (((B l).1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (B u).2 ≤ ((B u).1 : ℝ) * (2 : ℝ) ^ (B l).2 := by
    exact_mod_cast hnat
  have h2u : (0 : ℝ) < (2 : ℝ) ^ (B u).2 := by positivity
  have h2l : (0 : ℝ) < (2 : ℝ) ^ (B l).2 := by positivity
  have hhi_le_lo : hiBox B l ≤ loBox B u := by
    unfold hiBox loBox
    rw [div_le_div_iff₀ h2l h2u]; exact hreal
  have hlt1 : (B l).1 + 1 < 2 ^ (B l).2 := by
    have hu_lt := hv u
    have hmul : ((B l).1 + 1) * 2 ^ (B u).2 < 2 ^ (B l).2 * 2 ^ (B u).2 := by
      calc ((B l).1 + 1) * 2 ^ (B u).2 ≤ (B u).1 * 2 ^ (B l).2 := hnat
        _ < 2 ^ (B u).2 * 2 ^ (B l).2 := Nat.mul_lt_mul_of_pos_right hu_lt (by positivity)
        _ = 2 ^ (B l).2 * 2 ^ (B u).2 := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hql_lt : q l < hiBox B l := by
    have := (hq l).2; rwa [if_pos hlt1] at this
  have hqu_ge : loBox B u ≤ q u := (hq u).1
  linarith

def TipCond (q : Fin 10 → ℝ) (i0 i1 : Idx) (isF1 : Bool) : Prop :=
  let x := if isF1 then q i0 else 1 - q i0
  let y := if isF1 then q i1 else 1 - q i1
  319 / 1000 < x ∧ 319 / 1000 < y ∧ 209 / 1000 < x * y ∧ x * y < 821 / 1000

private lemma tipDead_sound {B : DBox} {q : Fin 10 → ℝ} (hv : BoxValid B) (hq : InBox B q)
    {i0 i1 : Idx} {isF1 : Bool} (hdead : tipDead B i0 i1 isF1 = true)
    (htip : TipCond q i0 i1 isF1) : False := by
  have h20 : (0 : ℝ) < (2 : ℝ) ^ (B i0).2 := by positivity
  have h21 : (0 : ℝ) < (2 : ℝ) ^ (B i1).2 := by positivity
  have hlo0 := (hq i0).1; have hhi0 := inBox_le_hi hq i0
  have hlo1 := (hq i1).1; have hhi1 := inBox_le_hi hq i1
  have hlo0_nn : 0 ≤ loBox B i0 := by unfold loBox; positivity
  have hlo1_nn : 0 ≤ loBox B i1 := by unfold loBox; positivity
  unfold TipCond at htip
  unfold tipDead at hdead
  cases isF1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
      Nat.shiftLeft_eq, one_mul] at htip hdead
    obtain ⟨hx, hy, hxy_lo, hxy_hi⟩ := htip
    have hrlo0_le : (((2 ^ (B i0).2 - ((B i0).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) ≤ 1 - q i0 := by
      have hsub : ((2 ^ (B i0).2 - ((B i0).1 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (B i0).2 - (((B i0).1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hv i0)]; push_cast; ring
      rw [hsub, sub_div, div_self h20.ne']; unfold hiBox at hhi0; linarith
    have hrhi0_ge : 1 - q i0 ≤ (((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) := by
      have hsub : ((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) = (2 : ℝ) ^ (B i0).2 - ((B i0).1 : ℝ) := by
        rw [Nat.cast_sub (Nat.le_of_lt (hv i0))]; push_cast; ring
      rw [hsub, sub_div, div_self h20.ne']; unfold loBox at hlo0; linarith
    have hrlo1_le : (((2 ^ (B i1).2 - ((B i1).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) ≤ 1 - q i1 := by
      have hsub : ((2 ^ (B i1).2 - ((B i1).1 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (B i1).2 - (((B i1).1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hv i1)]; push_cast; ring
      rw [hsub, sub_div, div_self h21.ne']; unfold hiBox at hhi1; linarith
    have hrhi1_ge : 1 - q i1 ≤ (((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) := by
      have hsub : ((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) = (2 : ℝ) ^ (B i1).2 - ((B i1).1 : ℝ) := by
        rw [Nat.cast_sub (Nat.le_of_lt (hv i1))]; push_cast; ring
      rw [hsub, sub_div, div_self h21.ne']; unfold loBox at hlo1; linarith
    have hnn0 : 0 ≤ 1 - q i0 := by linarith
    have hnn1 : 0 ≤ 1 - q i1 := by linarith
    rcases hdead with ((h1 | h2) | h3) | h4
    · have h1r : ((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) * 1000 ≤ 319 * (2 : ℝ) ^ (B i0).2 := by exact_mod_cast h1
      have : ((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2 ≤ 319 / 1000 := by
        rw [div_le_div_iff₀ h20 (by norm_num)]; linarith
      linarith
    · have h2r : ((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) * 1000 ≤ 319 * (2 : ℝ) ^ (B i1).2 := by exact_mod_cast h2
      have : ((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2 ≤ 319 / 1000 := by
        rw [div_le_div_iff₀ h21 (by norm_num)]; linarith
      linarith
    · have h3r : ((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) * ((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) * 1000 ≤
          209 * (2 : ℝ) ^ (B i0).2 * (2 : ℝ) ^ (B i1).2 := by exact_mod_cast h3
      have hprod : (1 - q i0) * (1 - q i1) ≤
          (((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) *
          (((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) :=
        mul_le_mul hrhi0_ge hrhi1_ge hnn1 (by positivity)
      have hle : (((2 ^ (B i0).2 - (B i0).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) *
          (((2 ^ (B i1).2 - (B i1).1 : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) ≤ 209 / 1000 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h20 h21) (by norm_num)]; linarith
      linarith
    · have h4r : 821 * (2 : ℝ) ^ (B i0).2 * (2 : ℝ) ^ (B i1).2 ≤
          ((2 ^ (B i0).2 - ((B i0).1 + 1) : ℕ) : ℝ) * ((2 ^ (B i1).2 - ((B i1).1 + 1) : ℕ) : ℝ) * 1000 := by
        exact_mod_cast h4
      have hprod : (((2 ^ (B i0).2 - ((B i0).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) *
          (((2 ^ (B i1).2 - ((B i1).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) ≤
          (1 - q i0) * (1 - q i1) :=
        mul_le_mul hrlo0_le hrlo1_le (by positivity) hnn0
      have hge : 821 / 1000 ≤ (((2 ^ (B i0).2 - ((B i0).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i0).2) *
          (((2 ^ (B i1).2 - ((B i1).1 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (B i1).2) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (mul_pos h20 h21)]; linarith
      linarith
  · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at htip hdead
    obtain ⟨hx, hy, hxy_lo, hxy_hi⟩ := htip
    have hnn0 : 0 ≤ q i0 := hlo0_nn.trans hlo0
    have hnn1 : 0 ≤ q i1 := hlo1_nn.trans hlo1
    rcases hdead with ((h1 | h2) | h3) | h4
    · have h1r : (((B i0).1 + 1 : ℕ) : ℝ) * 1000 ≤ 319 * (2 : ℝ) ^ (B i0).2 := by exact_mod_cast h1
      have : hiBox B i0 ≤ 319 / 1000 := by unfold hiBox; rw [div_le_div_iff₀ h20 (by norm_num)]; linarith
      linarith
    · have h2r : (((B i1).1 + 1 : ℕ) : ℝ) * 1000 ≤ 319 * (2 : ℝ) ^ (B i1).2 := by exact_mod_cast h2
      have : hiBox B i1 ≤ 319 / 1000 := by unfold hiBox; rw [div_le_div_iff₀ h21 (by norm_num)]; linarith
      linarith
    · have h3r : (((B i0).1 + 1 : ℕ) : ℝ) * (((B i1).1 + 1 : ℕ) : ℝ) * 1000 ≤
          209 * (2 : ℝ) ^ (B i0).2 * (2 : ℝ) ^ (B i1).2 := by exact_mod_cast h3
      have hprod : q i0 * q i1 ≤ hiBox B i0 * hiBox B i1 :=
        mul_le_mul hhi0 hhi1 hnn1 (by unfold hiBox; positivity)
      have hle : hiBox B i0 * hiBox B i1 ≤ 209 / 1000 := by
        unfold hiBox; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h20 h21) (by norm_num)]; linarith
      linarith
    · have h4r : 821 * (2 : ℝ) ^ (B i0).2 * (2 : ℝ) ^ (B i1).2 ≤
          ((B i0).1 : ℝ) * ((B i1).1 : ℝ) * 1000 := by exact_mod_cast h4
      have hprod : loBox B i0 * loBox B i1 ≤ q i0 * q i1 :=
        mul_le_mul hlo0 hlo1 hlo1_nn hnn0
      have hge : 821 / 1000 ≤ loBox B i0 * loBox B i1 := by
        unfold loBox; rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (mul_pos h20 h21)]; linarith
      linarith

private lemma boxHalf_valid {B : DBox} (hv : BoxValid B) (k : Idx) (right : Bool) :
    BoxValid (boxHalf B k right) := fun i => by
  unfold boxHalf
  by_cases h : i = k
  · subst h; rw [if_pos rfl]; have := hv i; rw [Nat.pow_succ, Nat.mul_two]
    cases right <;> dsimp <;> omega
  · rw [if_neg h]; exact hv i

private lemma boxHalf_split {B : DBox} {q : Fin 10 → ℝ} (hv : BoxValid B) (hq : InBox B q) (k : Idx) :
    (InBox (boxHalf B k false) q ∧ halfSub k false (localCoord (boxHalf B k false) q) = localCoord B q) ∨
    (InBox (boxHalf B k true) q ∧ halfSub k true (localCoord (boxHalf B k true) q) = localCoord B q) := by
  let mid : ℝ := (((2 * (B k).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ((B k).2 + 1))
  rcases lt_or_ge (q k) mid with hlt | hge
  · left
    refine ⟨fun i => ?_, funext fun j => ?_⟩
    · by_cases hi : i = k
      · subst hi
        have hlo : loBox (boxHalf B i false) i = loBox B i := by
          unfold loBox boxHalf; simp [pow_succ]; ring
        have hhi : hiBox (boxHalf B i false) i = mid := by
          unfold hiBox boxHalf mid; simp
        have hlt2 : (boxHalf B i false i).1 + 1 < 2 ^ (boxHalf B i false i).2 := by
          unfold boxHalf; simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have := hv i; rw [Nat.pow_succ, Nat.mul_two]; omega
        rw [hlo, if_pos hlt2, hhi]
        exact ⟨(hq i).1, hlt⟩
      · have hbi : boxHalf B k false i = B i := if_neg hi
        simp only [loBox, hiBox, hbi]; exact hq i
    · by_cases hj : j = k
      · subst hj; unfold halfSub localCoord loBox boxHalf; simp [pow_succ]; ring
      · unfold halfSub localCoord loBox boxHalf; simp [hj]
  · right
    refine ⟨fun i => ?_, funext fun j => ?_⟩
    · by_cases hi : i = k
      · subst hi
        have hlo : loBox (boxHalf B i true) i = mid := by
          unfold loBox boxHalf mid; simp
        have hhi : hiBox (boxHalf B i true) i = hiBox B i := by
          unfold hiBox boxHalf; simp [pow_succ]; ring
        have hiff : (boxHalf B i true i).1 + 1 < 2 ^ (boxHalf B i true i).2 ↔ (B i).1 + 1 < 2 ^ (B i).2 := by
          unfold boxHalf; simp only [↓reduceIte]; rw [Nat.pow_succ, Nat.mul_two]; omega
        rw [hlo, hhi]
        refine ⟨hge, ?_⟩
        have hqk := (hq i).2
        by_cases h1 : (B i).1 + 1 < 2 ^ (B i).2
        · rw [if_pos (hiff.mpr h1)]; rwa [if_pos h1] at hqk
        · rw [if_neg (fun h => h1 (hiff.mp h))]; rwa [if_neg h1] at hqk
      · have hbi : boxHalf B k true i = B i := if_neg hi
        simp only [loBox, hiBox, hbi]; exact hq i
    · by_cases hj : j = k
      · subst hj
        have h2ne : (2 : ℝ) ^ (B j).2 ≠ 0 := by positivity
        unfold halfSub localCoord loBox boxHalf
        simp only [↓reduceIte]
        rw [pow_succ]; field_simp; push_cast; ring
      · unfold halfSub localCoord loBox boxHalf; simp [hj]

private lemma checkTree_sound (ords : List (Idx × Idx)) (tips : List (Idx × Idx × Bool))
    (q : Fin 10 → ℝ)
    (hords : ∀ p ∈ ords, q p.1 ≤ q p.2)
    (htips : ∀ p ∈ tips, TipCond q p.1 p.2.1 p.2.2) :
    ∀ (tr : SWARTree) (B : DBox) (P : ℕ),
      BoxValid B → InBox B q →
      (∀ i ≥ N3, lane P i = 0) → (∀ i, lane P i ≤ SCALE) →
      checkTree ords tips B P tr = true →
      evalP P (localCoord B q) ≤ (THRESH : ℝ)
  | .leaf sosMask, B, P, _, hq, hz, hb, hchk =>
    leafCheck_sound hz hb hchk (localCoord B q) (localCoord_unit hq)
  | .pruneOrd u l, B, _, hv, hq, _, _, hchk => by
    simp only [checkTree, Bool.and_eq_true, hasOrd, List.any_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨p, hp, rfl, rfl⟩, hdead⟩ := hchk
    exact (ordDead_sound hv hq hdead (hords p hp)).elim
  | .pruneTip i0 i1 f, B, _, hv, hq, _, _, hchk => by
    simp only [checkTree, Bool.and_eq_true, hasTip, List.any_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨p, hp, ⟨rfl, rfl⟩, rfl⟩, hdead⟩ := hchk
    exact (tipDead_sound hv hq hdead (htips p hp)).elim
  | .split k left right, B, P, hv, hq, hz, hb, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    obtain ⟨hL, hR⟩ := hchk
    rcases boxHalf_split hv hq k with ⟨hqL, heqL⟩ | ⟨hqR, heqR⟩
    · have hvL := boxHalf_valid hv k false
      cases left with
      | pruneOrd u l =>
        simp only [Bool.and_eq_true, hasOrd, List.any_eq_true, beq_iff_eq] at hL
        obtain ⟨⟨p, hp, rfl, rfl⟩, hdead⟩ := hL
        exact (ordDead_sound hvL hqL hdead (hords p hp)).elim
      | pruneTip i0 i1 f =>
        simp only [Bool.and_eq_true, hasTip, List.any_eq_true, beq_iff_eq] at hL
        obtain ⟨⟨p, hp, ⟨rfl, rfl⟩, rfl⟩, hdead⟩ := hL
        exact (tipDead_sound hvL hqL hdead (htips p hp)).elim
      | leaf m =>
        obtain ⟨hz', hb', hev'⟩ := splitHalf_sound k false hb
        have hstep := hev' (localCoord (boxHalf B k false) q) (localCoord_unit hqL)
        rw [heqL] at hstep
        exact hstep.trans (checkTree_sound ords tips q hords htips (.leaf m) _ _ hvL hqL hz' hb' hL)
      | split k' l' r' =>
        obtain ⟨hz', hb', hev'⟩ := splitHalf_sound k false hb
        have hstep := hev' (localCoord (boxHalf B k false) q) (localCoord_unit hqL)
        rw [heqL] at hstep
        exact hstep.trans (checkTree_sound ords tips q hords htips (.split k' l' r') _ _ hvL hqL hz' hb' hL)
    · have hvR := boxHalf_valid hv k true
      cases right with
      | pruneOrd u l =>
        simp only [Bool.and_eq_true, hasOrd, List.any_eq_true, beq_iff_eq] at hR
        obtain ⟨⟨p, hp, rfl, rfl⟩, hdead⟩ := hR
        exact (ordDead_sound hvR hqR hdead (hords p hp)).elim
      | pruneTip i0 i1 f =>
        simp only [Bool.and_eq_true, hasTip, List.any_eq_true, beq_iff_eq] at hR
        obtain ⟨⟨p, hp, ⟨rfl, rfl⟩, rfl⟩, hdead⟩ := hR
        exact (tipDead_sound hvR hqR hdead (htips p hp)).elim
      | leaf m =>
        obtain ⟨hz', hb', hev'⟩ := splitHalf_sound k true hb
        have hstep := hev' (localCoord (boxHalf B k true) q) (localCoord_unit hqR)
        rw [heqR] at hstep
        exact hstep.trans (checkTree_sound ords tips q hords htips (.leaf m) _ _ hvR hqR hz' hb' hR)
      | split k' l' r' =>
        obtain ⟨hz', hb', hev'⟩ := splitHalf_sound k true hb
        have hstep := hev' (localCoord (boxHalf B k true) q) (localCoord_unit hqR)
        rw [heqR] at hstep
        exact hstep.trans (checkTree_sound ords tips q hords htips (.split k' l' r') _ _ hvR hqR hz' hb' hR)

theorem swar_bound {H T : ℕ} {ords : List (Idx × Idx)} {tips : List (Idx × Idx × Bool)}
    {tr : SWARTree} (hchk : checkSWAR H T ords tips tr = true)
    (q : Idx → I)
    (hords : ∀ p ∈ ords, (q p.1 : ℝ) ≤ (q p.2 : ℝ))
    (htips : ∀ p ∈ tips, TipCond (fun k => (q k : ℝ)) p.1 p.2.1 p.2.2) :
    Bundles.avg q (Bundles.ind ∘ read H) * Bundles.avg q (Bundles.ind ∘ read T) < (value 7) ^ 2 := by
  let qR : Fin 10 → ℝ := fun k => (q k : ℝ)
  have hrootV : BoxValid rootBox := fun _ => by unfold rootBox; decide
  have hrootIn : InBox rootBox qR := fun k => by
    unfold loBox hiBox rootBox; simp [qR, (q k).property.1, (q k).property.2]
  have hloc : localCoord rootBox qR = qR := by
    funext k; unfold localCoord loBox rootBox; simp
  obtain ⟨hz, hb, _, hev⟩ := mulMask_sound 10 (le_refl 10) H T
  have hbound := checkTree_sound ords tips qR hords htips tr rootBox (mulMask 10 H T)
    hrootV hrootIn hz hb hchk
  rw [hloc, evalP_eq_evalPn, hev qR, maskAvg_eq_avg H q, maskAvg_eq_avg T q] at hbound
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by rw [SCALE_eq]; norm_num
  have hprod_le : Bundles.avg q (Bundles.ind ∘ read H) * Bundles.avg q (Bundles.ind ∘ read T) ≤
      (THRESH : ℝ) / (SCALE : ℝ) := by
    rw [le_div_iff₀ hSpos]; linarith
  have hvlo : (69549009835414900077725332562511 : ℝ) / (10 : ℝ) ^ 33 < value 7 :=
    Seven.lower_numeric
  have hthr_lt : (THRESH : ℝ) / (SCALE : ℝ) <
      ((69549009835414900077725332562511 : ℝ) / (10 : ℝ) ^ 33) ^ 2 := by
    rw [THRESH_eq, SCALE_eq]; norm_num
  have hsq : ((69549009835414900077725332562511 : ℝ) / (10 : ℝ) ^ 33) ^ 2 < (value 7) ^ 2 :=
    sq_lt_sq' (by linarith [show (0 : ℝ) < 69549009835414900077725332562511 / (10 : ℝ) ^ 33 by norm_num]) hvlo
  exact lt_of_le_of_lt hprod_le (hthr_lt.trans hsq)

end

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenSWAR
