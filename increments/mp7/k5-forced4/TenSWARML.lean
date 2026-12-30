import TenSWARCore

/-! # 1024-Lane Multilinear SWAR, Exact Real-Array Lift/Split, `leafLin`, and `leafHT`

Provides:
1. 1024-lane (`2^10`) multilinear SWAR (`initML`, `splitML`, `lift3Aux`) with exact
   lane-by-lane `+1`-per-split real coefficient tracking (`exactSplit`, `exactSplitML`, `exactLift3Aux`).
2. `leafLinCheck` (`u^2 H + (1 - u)^2 T ≤ v_lo` on 1024 corners) + `leafLin_sound`.
3. `leafHTCheck` (`H T + (b/256) M ≤ rhs` for all 6 shifted hyperbola modes) + `leafHT_sound`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARML
open BinaryReduction (I)
open Bundles.Masks (Idx)
open TenSWARBase (vLoR htModeBNum htModeRhs lin_bound_sound htMode_sound)
open TenSWARCore

/-! ## 1. 1024-Lane (`2^10`) Bitwise SWAR Primitives -/

def N2 : ℕ := 1024

def rep2 (x s : ℕ) : ℕ := x + (x <<< s)

def buildAll2Loop : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, step, acc => buildAll2Loop n (2 * step) (rep2 acc step)

def buildAll2 (v : ℕ) : ℕ := buildAll2Loop 10 W v

def buildBit0Loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | n + 1, i, k, step, acc =>
    let acc' := if i == k then acc else rep2 acc step
    buildBit0Loop n (i + 1) k (2 * step) acc'

def buildBit0 (k v : ℕ) : ℕ := buildBit0Loop 10 0 k W v

def ALL2_BIT28 : ℕ := buildAll2 (1 <<< 28)
def ALL2_TOP4  : ℕ := buildAll2 (0xF <<< 28)
def ALL2_511   : ℕ := buildAll2 511
def ALL2_LO23  : ℕ := buildAll2 ((1 <<< 23) - 1)
def ALL2_255   : ℕ := buildAll2 255
def ALL2_LO24  : ℕ := buildAll2 ((1 <<< 24) - 1)
def LIN_RHS    : ℕ := 9334696
def ALL2_BIAS_LINRHS : ℕ := buildAll2 (BIAS + LIN_RHS)

def ALL_BIAS_HT0 : ℕ := buildAll (BIAS + htModeRhs 0)
def ALL_BIAS_HT1 : ℕ := buildAll (BIAS + htModeRhs 1)
def ALL_BIAS_HT2 : ℕ := buildAll (BIAS + htModeRhs 2)
def ALL_BIAS_HT3 : ℕ := buildAll (BIAS + htModeRhs 3)
def ALL_BIAS_HT4 : ℕ := buildAll (BIAS + htModeRhs 4)
def ALL_BIAS_HT5 : ℕ := buildAll (BIAS + htModeRhs 5)

def getBiasHT (m : Fin 6) : ℕ :=
  match m with
  | 0 => ALL_BIAS_HT0 | 1 => ALL_BIAS_HT1 | 2 => ALL_BIAS_HT2
  | 3 => ALL_BIAS_HT3 | 4 => ALL_BIAS_HT4 | 5 => ALL_BIAS_HT5

lemma getBiasHT_eq (m : Fin 6) : getBiasHT m = buildAll (BIAS + htModeRhs m) := by
  fin_cases m <;> rfl

structure Axis2Masks where
  s2   : ℕ
  m0   : ℕ
  m1   : ℕ
  one0 : ℕ
  val0 : ℕ

def mkAxis2 (k : ℕ) : Axis2Masks :=
  let s2 := W * (1 <<< k)
  let m0 := buildBit0 k ((1 <<< 32) - 1)
  { s2 := s2
    m0 := m0
    m1 := m0 <<< s2
    one0 := buildBit0 k 1
    val0 := buildBit0 k ((1 <<< 27) - 1) }

def AX2_0 : Axis2Masks := mkAxis2 0
def AX2_1 : Axis2Masks := mkAxis2 1
def AX2_2 : Axis2Masks := mkAxis2 2
def AX2_3 : Axis2Masks := mkAxis2 3
def AX2_4 : Axis2Masks := mkAxis2 4
def AX2_5 : Axis2Masks := mkAxis2 5
def AX2_6 : Axis2Masks := mkAxis2 6
def AX2_7 : Axis2Masks := mkAxis2 7
def AX2_8 : Axis2Masks := mkAxis2 8
def AX2_9 : Axis2Masks := mkAxis2 9

def getAx2 (k : ℕ) : Axis2Masks :=
  match k with
  | 0 => AX2_0 | 1 => AX2_1 | 2 => AX2_2 | 3 => AX2_3 | 4 => AX2_4
  | 5 => AX2_5 | 6 => AX2_6 | 7 => AX2_7 | 8 => AX2_8 | _ => AX2_9

lemma getAx2_eq (k : Idx) : getAx2 k.val = mkAxis2 k.val := by
  fin_cases k <;> rfl

def initMLAux : ℕ → ℕ → ℕ
  | 0, M => if M &&& 1 == 1 then SCALE else 0
  | n + 1, M =>
    if M == 0 then 0
    else
      let half := 1 <<< n
      let loMask := (1 <<< half) - 1
      let L0 := initMLAux n (M &&& loMask)
      let L1 := initMLAux n (M >>> half)
      L0 + (L1 <<< (W * half))

def initML (M : ℕ) : ℕ := initMLAux 10 M

def splitML (ax : Axis2Masks) (right : Bool) (M : ℕ) : ℕ :=
  let c0 := M &&& ax.m0
  let c1 := (M &&& ax.m1) >>> ax.s2
  let mid := ((c0 + c1 + ax.one0) >>> 1) &&& ax.val0
  if right then mid + (c1 <<< ax.s2) else c0 + (mid <<< ax.s2)

def buildAllN (n v : ℕ) : ℕ := buildAllLoop n W v

def B3_ONE0 : ℕ := buildAllN 0 1
def B3_ONE1 : ℕ := buildAllN 1 1
def B3_ONE2 : ℕ := buildAllN 2 1
def B3_ONE3 : ℕ := buildAllN 3 1
def B3_ONE4 : ℕ := buildAllN 4 1
def B3_ONE5 : ℕ := buildAllN 5 1
def B3_ONE6 : ℕ := buildAllN 6 1
def B3_ONE7 : ℕ := buildAllN 7 1
def B3_ONE8 : ℕ := buildAllN 8 1
def B3_ONE9 : ℕ := buildAllN 9 1

def getB3One : ℕ → ℕ
  | 0 => B3_ONE0 | 1 => B3_ONE1 | 2 => B3_ONE2 | 3 => B3_ONE3 | 4 => B3_ONE4
  | 5 => B3_ONE5 | 6 => B3_ONE6 | 7 => B3_ONE7 | 8 => B3_ONE8 | _ => B3_ONE9

def B3_M28_0 : ℕ := buildAllN 0 ((1 <<< 28) - 1)
def B3_M28_1 : ℕ := buildAllN 1 ((1 <<< 28) - 1)
def B3_M28_2 : ℕ := buildAllN 2 ((1 <<< 28) - 1)
def B3_M28_3 : ℕ := buildAllN 3 ((1 <<< 28) - 1)
def B3_M28_4 : ℕ := buildAllN 4 ((1 <<< 28) - 1)
def B3_M28_5 : ℕ := buildAllN 5 ((1 <<< 28) - 1)
def B3_M28_6 : ℕ := buildAllN 6 ((1 <<< 28) - 1)
def B3_M28_7 : ℕ := buildAllN 7 ((1 <<< 28) - 1)
def B3_M28_8 : ℕ := buildAllN 8 ((1 <<< 28) - 1)
def B3_M28_9 : ℕ := buildAllN 9 ((1 <<< 28) - 1)

def getB3M28 : ℕ → ℕ
  | 0 => B3_M28_0 | 1 => B3_M28_1 | 2 => B3_M28_2 | 3 => B3_M28_3 | 4 => B3_M28_4
  | 5 => B3_M28_5 | 6 => B3_M28_6 | 7 => B3_M28_7 | 8 => B3_M28_8 | _ => B3_M28_9

/-- Lift a `2^n`-lane multilinear SWAR word to a `3^n`-lane degree-2 Bernstein SWAR word. -/
def lift3Aux : ℕ → ℕ → ℕ
  | 0, M => M
  | n + 1, M =>
    if M == 0 then 0
    else
      let half := 1 <<< n
      let sIn := W * half
      let loMask := (1 <<< sIn) - 1
      let A0 := lift3Aux n (M &&& loMask)
      let A2 := lift3Aux n (M >>> sIn)
      let A1 := ((A0 + A2 + getB3One n) >>> 1) &&& getB3M28 n
      let sOut := W * pow3 n
      A0 + (A1 <<< sOut) + (A2 <<< (2 * sOut))

def lift3 (M : ℕ) : ℕ := lift3Aux 10 M

def leafLinCheck (Hml Tml uNum : ℕ) : Bool :=
  if uNum > 32 then false
  else
    let Hs := ((Hml + ALL2_511) >>> 9) &&& ALL2_LO23
    let Ts := ((Tml + ALL2_511) >>> 9) &&& ALL2_LO23
    let cH := uNum * uNum
    let cT := (32 - uNum) * (32 - uNum)
    let D := ALL2_BIAS_LINRHS - (cH * Hs + cT * Ts)
    (D &&& ALL2_TOP4) == ALL2_BIT28

def leafHTCheck (P Hml Tml : ℕ) (m : Fin 6) (swap : Bool) (sosMask : ℕ) : Bool :=
  let bNum := htModeBNum m
  let biasRhs := getBiasHT m
  let D :=
    if bNum == 0 then biasRhs - P
    else
      let src := if swap then Tml else Hml
      let Mq := bNum * (((src + ALL2_255) >>> 8) &&& ALL2_LO24)
      let M3 := lift3 Mq
      biasRhs - (P + M3)
  let D' := sosApply20 sosMask D
  (D' &&& ALL_TOP4) == ALL_BIT28

/-! ## 2. Lane Characterizations for 1024-Lane SWAR -/

lemma lane_rep2 {X m : ℕ} (hzero : ∀ i ≥ m, lane X i = 0) (i : ℕ) :
    lane (rep2 X (W * m)) i = if i < 2 * m then lane X (i % m) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mul_zero, rep2, Nat.shiftLeft_zero, Nat.not_lt_zero, ↓reduceIte]
    have hX0 : X = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have := lane_testBit X (k / W) (k % W)
      have hltW : k % W < W := Nat.mod_lt _ (by decide)
      rw [hzero _ (Nat.zero_le _), Nat.zero_testBit] at this
      simp only [hltW, decide_true, Bool.true_and, Nat.div_add_mod] at this
      rw [Nat.zero_testBit]; exact this.symm
    subst hX0; exact lane_zero i
  · have hsh : ∀ j, lane (X <<< (W * m)) j = if m ≤ j then lane X (j - m) else 0 :=
      lane_shiftLeft X m
    have hb : ∀ j, lane X j + lane (X <<< (W * m)) j < 2 ^ W := fun j => by
      rw [hsh]
      by_cases h1 : j < m
      · rw [if_neg (by omega), Nat.add_zero]; exact lane_lt X j
      · rw [hzero j (by omega), Nat.zero_add, if_pos (by omega)]; exact lane_lt X (j - m)
    unfold rep2
    rw [lane_add_of_bound hb i, hsh i]
    by_cases h1 : i < m
    · simp [show i < 2 * m by omega, show ¬m ≤ i by omega, Nat.mod_eq_of_lt h1]
    · by_cases h2 : i < 2 * m
      · have hmod : i % m = i - m := by
          have : i = (i - m) + m := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [h2, show m ≤ i by omega, hzero i (by omega), hmod]
      · simp [h2, show m ≤ i by omega, hzero i (by omega), hzero (i - m) (by omega)]

lemma lane_buildAll2Loop : ∀ (n m v : ℕ), (∀ i ≥ m, lane v i = 0) →
    ∀ i, lane (buildAll2Loop n (W * m) v) i = if i < 2 ^ n * m then lane v (i % m) else 0
  | 0, m, v, hzero, i => by
    simp only [buildAll2Loop, pow_zero, one_mul]
    by_cases hi : i < m
    · rw [if_pos hi, Nat.mod_eq_of_lt hi]
    · rw [if_neg hi, hzero i (by omega)]
  | n + 1, m, v, hzero, i => by
    rw [buildAll2Loop, show 2 * (W * m) = W * (2 * m) by ring]
    have hr := lane_rep2 hzero
    have hz' : ∀ j ≥ 2 * m, lane (rep2 v (W * m)) j = 0 := fun j hj => by rw [hr j, if_neg (by omega)]
    rw [lane_buildAll2Loop n (2 * m) (rep2 v (W * m)) hz' i]
    have hpow : 2 ^ (n + 1) * m = 2 ^ n * (2 * m) := by ring
    rw [hpow]
    by_cases hi : i < 2 ^ n * (2 * m)
    · have hpos : 0 < 2 * m := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, Nat.mul_zero] at hi; omega
      have hdvd : m ∣ 2 * m := ⟨2, by ring⟩; simp [hi, hr, Nat.mod_lt i hpos, Nat.mod_mod_of_dvd i hdvd]
    · simp [hi]

lemma lane_buildAll2 {v : ℕ} (hv : v < 2 ^ W) :
    ∀ i, lane (buildAll2 v) i = if i < N2 then v else 0 := fun i => by
  unfold buildAll2
  have hz : ∀ j ≥ 1, lane v j = 0 := fun j hj => by
    rw [lane_eq_div_mod]
    have : v < 2 ^ (W * j) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by rw [W_eq]; omega))
    rw [Nat.div_eq_of_lt this]; rfl
  have h := lane_buildAll2Loop 10 1 v hz i
  simp only [Nat.mul_one, Nat.mod_one] at h
  rw [h, show (2 ^ 10 : ℕ) = N2 by decide]
  split_ifs
  · rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
  · rfl

lemma lane_buildAllN {n v : ℕ} (hv : v < 2 ^ W) :
    ∀ i, lane (buildAllN n v) i = if i < pow3 n then v else 0 := fun i => by
  unfold buildAllN
  have hz : ∀ j ≥ 1, lane v j = 0 := fun j hj => by
    rw [lane_eq_div_mod]
    have : v < 2 ^ (W * j) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by rw [W_eq]; omega))
    rw [Nat.div_eq_of_lt this]; rfl
  have h := lane_buildAllLoop n 1 v hz i
  simp only [Nat.mul_one, Nat.one_mul, Nat.mod_one] at h
  rw [h]
  split_ifs
  · rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
  · rfl

lemma getB3One_eq {n : ℕ} (hn : n < 10) : getB3One n = buildAllN n 1 := by
  interval_cases n <;> rfl

lemma getB3M28_eq {n : ℕ} (hn : n < 10) : getB3M28 n = buildAllN n ((1 <<< 28) - 1) := by
  interval_cases n <;> rfl

private lemma pow2_dvd_pow2 {k d : ℕ} (hkd : k < d) : ∃ q, 2 ^ d = 2 * 2 ^ k * q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkd
  refine ⟨2 ^ m, ?_⟩
  rw [show k + m + 1 = k + 1 + m by omega, pow_add, pow_succ]; ring

lemma lane_buildBit0Loop : ∀ (n d k acc : ℕ),
    (∀ i ≥ 2 ^ d, lane acc i = 0) →
    (∀ i < 2 ^ d, lane acc i =
      if k < d then (if (i / 2 ^ k) % 2 = 0 then lane acc 0 else 0) else lane acc 0) →
    ∀ i, lane (buildBit0Loop n d k (W * 2 ^ d) acc) i =
      if i < 2 ^ (d + n) then
        if k < d + n then (if (i / 2 ^ k) % 2 = 0 then lane acc 0 else 0) else lane acc 0
      else 0
  | 0, d, k, acc, hzero, hval, i => by
    simp only [buildBit0Loop, Nat.add_zero]
    by_cases hi : i < 2 ^ d
    · rw [if_pos hi, hval i hi]
    · rw [if_neg hi, hzero i (by omega)]
  | n + 1, d, k, acc, hzero, hval, i => by
    simp only [buildBit0Loop]
    rw [show 2 * (W * 2 ^ d) = W * 2 ^ (d + 1) by rw [pow_succ]; ring]
    have hp2d : 0 < 2 ^ d := Nat.two_pow_pos d
    have hacc0 : lane (if d == k then acc else rep2 acc (W * 2 ^ d)) 0 = lane acc 0 := by
      split_ifs
      · rfl
      · rw [lane_rep2 hzero 0, if_pos (by omega), Nat.zero_mod]
    have hzero' : ∀ j ≥ 2 ^ (d + 1), lane (if d == k then acc else rep2 acc (W * 2 ^ d)) j = 0 := fun j hj => by
      rw [pow_succ, Nat.mul_two] at hj
      split_ifs
      · exact hzero j (by omega)
      · rw [lane_rep2 hzero j, if_neg (by omega)]
    have hval' : ∀ j < 2 ^ (d + 1), lane (if d == k then acc else rep2 acc (W * 2 ^ d)) j =
        if k < d + 1 then (if (j / 2 ^ k) % 2 = 0 then lane (if d == k then acc else rep2 acc (W * 2 ^ d)) 0 else 0)
        else lane (if d == k then acc else rep2 acc (W * 2 ^ d)) 0 := by
      intro j hj
      rw [hacc0]
      rw [pow_succ] at hj
      by_cases hdk : d = k
      · subst hdk
        simp only [beq_self_eq_true, ↓reduceIte, Nat.lt_succ_self]
        by_cases hlt : j < 2 ^ d
        · have hdiv0 : j / 2 ^ d = 0 := Nat.div_eq_of_lt hlt
          rw [if_pos (by simp [hdiv0]), hval j hlt, if_neg (lt_irrefl d)]
        · have hge1 : 1 ≤ j / 2 ^ d := (Nat.le_div_iff_mul_le hp2d).mpr (by omega)
          have hlt2 : j / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul hp2d).mpr (by omega)
          have hne0 : (j / 2 ^ d) % 2 ≠ 0 := by rw [Nat.mod_eq_of_lt hlt2]; omega
          rw [if_neg hne0, hzero j (by omega)]
      · have hbeq : (d == k) = false := beq_false_of_ne hdk
        rw [hbeq, if_neg (by decide), lane_rep2 hzero j, if_pos (by omega)]
        have hlt : j % 2 ^ d < 2 ^ d := Nat.mod_lt j hp2d
        rw [hval (j % 2 ^ d) hlt]
        by_cases hkd : k < d
        · simp only [hkd, show k < d + 1 by omega, ↓reduceIte]
          obtain ⟨q, hq⟩ := pow2_dvd_pow2 hkd
          have hdiv_mod : (j % 2 ^ d) / 2 ^ k % 2 = (j / 2 ^ k) % 2 := by
            have hj_eq : j = 2 ^ d * (j / 2 ^ d) + j % 2 ^ d := (Nat.div_add_mod j (2 ^ d)).symm
            have hq1 : 2 ^ d * (j / 2 ^ d) = 2 ^ k * (2 * q * (j / 2 ^ d)) := by rw [hq]; ring
            have h1 : j / 2 ^ k = 2 * q * (j / 2 ^ d) + (j % 2 ^ d) / 2 ^ k := by
              conv_lhs => rw [hj_eq, hq1]
              rw [Nat.mul_add_div (Nat.two_pow_pos k)]
            rw [h1, show 2 * q * (j / 2 ^ d) = 2 * (q * (j / 2 ^ d)) by ring, Nat.mul_add_mod]
          rw [hdiv_mod]
        · simp only [hkd, show ¬(k < d + 1) by omega, ↓reduceIte]
    have hrec := lane_buildBit0Loop n (d + 1) k _ hzero' hval' i
    rw [hacc0, show d + 1 + n = d + (n + 1) by omega] at hrec
    exact hrec

lemma lane_buildBit0 {k v : ℕ} (hk : k < 10) (hv : v < 2 ^ W) (i : ℕ) :
    lane (buildBit0 k v) i = if i < N2 ∧ (i / 2 ^ k) % 2 = 0 then v else 0 := by
  unfold buildBit0
  have hzero : ∀ j ≥ 2 ^ 0, lane v j = 0 := fun j hj => by
    rw [lane_eq_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega)
      (by rw [W_eq]; omega))), Nat.zero_mod]
  have hval : ∀ j < 2 ^ 0, lane v j =
      if k < 0 then (if (j / 2 ^ k) % 2 = 0 then lane v 0 else 0) else lane v 0 := fun j hj => by
    have : j = 0 := by omega
    subst this; simp
  have h := lane_buildBit0Loop 10 0 k v hzero hval i
  have hv0 : lane v 0 = v := by
    rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv]
  have hN2 : 2 ^ 10 = N2 := rfl
  rw [pow_zero, Nat.mul_one, Nat.zero_add, hv0, hN2, if_pos hk] at h
  rw [h]
  by_cases h1 : i < N2 <;> by_cases h2 : (i / 2 ^ k) % 2 = 0 <;> simp [h1, h2]

lemma lane_loMask (n M i : ℕ) :
    lane (M &&& ((1 <<< (W * n)) - 1)) i = if i < n then lane M i else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · rw [if_pos hi, lane_testBit]
    by_cases hb : b < W
    · have hlt : W * i + b < W * n := by
        calc W * i + b < W * i + W := by omega
          _ = W * (i + 1) := by ring
          _ ≤ W * n := Nat.mul_le_mul_left W hi
      simp [hb, hlt]
    · simp [hb]
  · rw [if_neg hi, Nat.zero_testBit]
    have hge : W * n ≤ W * i + b := by
      have : W * n ≤ W * i := Nat.mul_le_mul_left W (by omega)
      omega
    simp [show ¬(W * i + b < W * n) by omega]

lemma lane_shiftRight_lanes (n M i : ℕ) :
    lane (M >>> (W * n)) i = lane M (i + n) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit, lane_testBit, Nat.testBit_shiftRight]
  have hidx : W * n + (W * i + b) = W * (i + n) + b := by ring
  rw [hidx]

lemma lane_initMLAux : ∀ (n M i : ℕ),
    lane (initMLAux n M) i = if i < 2 ^ n ∧ M.testBit i then SCALE else 0
  | 0, M, i => by
    unfold initMLAux
    have hbit0 : (M &&& 1 == 1) = M.testBit 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]
    rw [hbit0]
    by_cases hi : i = 0
    · subst hi
      cases hb : M.testBit 0
      · simp [lane_zero]
      · simp only [↓reduceIte, pow_zero, Nat.zero_lt_one, and_self]
        rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
          Nat.mod_eq_of_lt (by rw [SCALE_eq, two_pow_W_eq]; decide)]
    · have hge : ¬(i < 2 ^ 0) := by omega
      simp only [hge, false_and, ↓reduceIte]
      split_ifs
      · rw [lane_eq_div_mod, Nat.div_eq_of_lt (by
          rw [SCALE_eq, W_eq]
          exact lt_of_lt_of_le (by decide : 2 ^ 26 < 2 ^ 32)
            (Nat.pow_le_pow_right (by omega) (by omega))), Nat.zero_mod]
      · exact lane_zero i
  | n + 1, M, i => by
    unfold initMLAux
    by_cases hM : M = 0
    · subst hM; simp [lane_zero]
    · have hMb : (M == 0) = false := beq_false_of_ne hM
      rw [hMb]; simp only [Bool.false_eq_true, ↓reduceIte]
      set half := 1 <<< n
      have hhalf : half = 2 ^ n := by simp [half, Nat.shiftLeft_eq]
      have hL0 := lane_initMLAux n (M &&& ((1 <<< half) - 1))
      have hL1 := lane_initMLAux n (M >>> half)
      have hb : ∀ j, lane (initMLAux n (M &&& ((1 <<< half) - 1))) j +
          lane (initMLAux n (M >>> half) <<< (W * half)) j < 2 ^ W := fun j => by
        rw [hL0 j, lane_shiftLeft, hL1, hhalf]
        by_cases hj : j < 2 ^ n
        · rw [if_neg (show ¬(2 ^ n ≤ j) by omega), Nat.add_zero]
          split_ifs
          · rw [SCALE_eq, two_pow_W_eq]; decide
          · rw [two_pow_W_eq]; decide
        · rw [if_neg (show ¬(j < 2 ^ n ∧ (M &&& ((1 <<< 2 ^ n) - 1)).testBit j = true) by omega),
            Nat.zero_add, if_pos (show 2 ^ n ≤ j by omega)]
          split_ifs
          · rw [SCALE_eq, two_pow_W_eq]; decide
          · rw [two_pow_W_eq]; decide
      rw [lane_add_of_bound hb i, hL0 i, lane_shiftLeft, hL1, hhalf]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      by_cases hi : i < 2 ^ n
      · rw [if_neg (show ¬(2 ^ n ≤ i) by omega), Nat.add_zero]
        have htb : (M &&& ((1 <<< 2 ^ n) - 1)).testBit i = M.testBit i := by
          rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          simp [hi]
        rw [htb]
        have hi2 : i < 2 ^ (n + 1) := by omega
        simp [hi, hi2]
      · rw [if_neg (show ¬(i < 2 ^ n ∧ (M &&& ((1 <<< 2 ^ n) - 1)).testBit i = true) by omega),
          Nat.zero_add, if_pos (show 2 ^ n ≤ i by omega)]
        have htb : (M >>> 2 ^ n).testBit (i - 2 ^ n) = M.testBit i := by
          rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega)]
        rw [htb]
        by_cases hi2 : i < 2 ^ (n + 1)
        · have hsub : i - 2 ^ n < 2 ^ n := by omega
          simp [hi2, hsub]
        · have hsub : ¬(i - 2 ^ n < 2 ^ n) := by omega
          simp [hi2, hsub]

lemma lane_initML (M i : ℕ) :
    lane (initML M) i = if i < N2 ∧ M.testBit i then SCALE else 0 := by
  simpa [initML, show (2 ^ 10 : ℕ) = N2 by decide] using lane_initMLAux 10 M i

lemma lane_initML_le (M i : ℕ) : lane (initML M) i ≤ SCALE := by
  rw [lane_initML]; split_ifs <;> omega

lemma lane_initML_zero (M : ℕ) {i : ℕ} (hi : N2 ≤ i) : lane (initML M) i = 0 := by
  rw [lane_initML, if_neg (by omega)]

/-! ## 3. Exact Real Multilinear & Degree-2 Bernstein Evaluators and Lane Tracking -/

noncomputable section

def evalReal (c : ℕ → ℝ) (t : Fin 10 → ℝ) : ℝ :=
  ∑ idx ∈ Finset.range N3, c idx * B10 idx t

lemma evalP_eq_evalReal (P : ℕ) (t : Fin 10 → ℝ) :
    evalP P t = evalReal (fun i => (lane P i : ℝ)) t := rfl

lemma evalReal_mono {c₁ c₂ : ℕ → ℝ} {t : Fin 10 → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (h : ∀ i < N3, c₁ i ≤ c₂ i) :
    evalReal c₁ t ≤ evalReal c₂ t := by
  unfold evalReal
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi)) (B10_nonneg i ht)

lemma evalReal_add (c₁ c₂ : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal (fun i => c₁ i + c₂ i) t = evalReal c₁ t + evalReal c₂ t := by
  unfold evalReal; simp_rw [add_mul, Finset.sum_add_distrib]

lemma evalReal_sub (c₁ c₂ : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal (fun i => c₁ i - c₂ i) t = evalReal c₁ t - evalReal c₂ t := by
  unfold evalReal; simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma evalReal_const (a : ℝ) (t : Fin 10 → ℝ) :
    evalReal (fun _ => a) t = a := by
  unfold evalReal; rw [← Finset.mul_sum, B10_sum, mul_one]

lemma evalReal_scale (a : ℝ) (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal (fun i => a * c i) t = a * evalReal c t := by
  unfold evalReal; simp_rw [mul_assoc, ← Finset.mul_sum]

def exactSplit (k : Idx) (right : Bool) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  let s := pow3 k.val
  let b := i - dig k.val i * s
  if right then
    match dig k.val i with
    | 0 => (c b + 2 * c (b + s) + c (b + 2 * s)) / 4
    | 1 => (c (b + s) + c (b + 2 * s)) / 2
    | _ => c (b + 2 * s)
  else
    match dig k.val i with
    | 0 => c b
    | 1 => (c b + c (b + s)) / 2
    | _ => (c b + 2 * c (b + s) + c (b + 2 * s)) / 4

private lemma base_dig_eq (k : Idx) (i : ℕ) :
    let s := pow3 k.val
    let b := i - dig k.val i * s
    dig k.val b = 0 ∧ i = b + dig k.val i * s ∧ (i < N3 → b < N3) := by
  intro s b
  have hs : 0 < s := pow3_pos k.val
  have hd : dig k.val i < 3 := Nat.mod_lt _ (by omega)
  have hle : dig k.val i * s ≤ i := by
    have hq : dig k.val i ≤ i / s := Nat.mod_le _ 3
    calc dig k.val i * s ≤ (i / s) * s := Nat.mul_le_mul_right s hq
      _ ≤ i := Nat.div_mul_le_self i s
  have hi_eq : i = b + dig k.val i * s := (Nat.sub_add_cancel hle).symm
  have hdiv_b : b / s = i / s - dig k.val i := by
    have h1 : i / s = b / s + dig k.val i := by
      conv_lhs => rw [hi_eq]
      exact Nat.add_mul_div_right b (dig k.val i) hs
    exact (Nat.sub_eq_of_eq_add h1).symm
  have hdig_b : dig k.val b = 0 := by
    unfold dig
    change b / s % 3 = 0
    rw [hdiv_b]
    change (i / s - (i / s) % 3) % 3 = 0
    have := Nat.div_add_mod (i / s) 3
    have : i / s - (i / s) % 3 = 3 * ((i / s) / 3) := by omega
    rw [this, Nat.mul_mod_right]
  exact ⟨hdig_b, hi_eq, fun hi => by omega⟩

lemma evalReal_exactSplit (k : Idx) (right : Bool) (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal (exactSplit k right c) t = evalReal c (halfSub k right t) := by
  unfold evalReal
  rw [sum_range_N3_by_axis k, sum_range_N3_by_axis k]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_filter.mp hi
  have hd0 : dig k.val i = 0 := hi'.2
  set s := pow3 k.val
  have hd1 : dig k.val (i + s) = 1 := by
    unfold dig; rw [show i + s = i + 1 * s by ring, Nat.add_mul_div_right _ _ (pow3_pos k.val)]
    unfold dig at hd0; omega
  have hd2 : dig k.val (i + 2 * s) = 2 := by
    unfold dig; rw [Nat.add_mul_div_right _ _ (pow3_pos k.val)]
    unfold dig at hd0; omega
  have hb0 : exactSplit k right c i =
      if right then (c i + 2 * c (i + s) + c (i + 2 * s)) / 4 else c i := by
    unfold exactSplit; simp [hd0, s]
  have hb1 : exactSplit k right c (i + s) =
      if right then (c (i + s) + c (i + 2 * s)) / 2 else (c i + c (i + s)) / 2 := by
    unfold exactSplit; simp [hd1, s]
  have hb2 : exactSplit k right c (i + 2 * s) =
      if right then c (i + 2 * s) else (c i + 2 * c (i + s) + c (i + 2 * s)) / 4 := by
    unfold exactSplit; simp [hd2, s]
  rw [hb0, hb1, hb2]
  have hBt := B10_split_axis k i hd0 t
  have hBh := B10_split_axis k i hd0 (halfSub k right t)
  have hrest :
      (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val i) (halfSub k right t j)) =
      (∏ j ∈ Finset.univ.erase k, bern2 (dig j.val i) (t j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [halfSub, hne]
  rw [hBt.1, hBt.2.1, hBt.2.2, hBh.1, hBh.2.1, hBh.2.2, hrest]
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, halfSub, bern2] <;> ring

private lemma nat_div2_ceil_bounds (a b : ℕ) (ca cb d : ℝ)
    (haL : ca ≤ (a : ℝ)) (haU : (a : ℝ) ≤ ca + d)
    (hbL : cb ≤ (b : ℝ)) (hbU : (b : ℝ) ≤ cb + d) :
    (ca + cb) / 2 ≤ (((a + b + 1) / 2 : ℕ) : ℝ) ∧
    (((a + b + 1) / 2 : ℕ) : ℝ) ≤ (ca + cb) / 2 + (d + 1) := by
  have hnat1 : a + b ≤ 2 * ((a + b + 1) / 2) := by omega
  have hnat2 : 2 * ((a + b + 1) / 2) ≤ a + b + 1 := by omega
  have hr1 : (a : ℝ) + (b : ℝ) ≤ 2 * (((a + b + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat1
  have hr2 : 2 * (((a + b + 1) / 2 : ℕ) : ℝ) ≤ (a : ℝ) + (b : ℝ) + 1 := by exact_mod_cast hnat2
  constructor <;> linarith

private lemma nat_div4_ceil_bounds (a b c : ℕ) (ca cb cc d : ℝ)
    (haL : ca ≤ (a : ℝ)) (haU : (a : ℝ) ≤ ca + d)
    (hbL : cb ≤ (b : ℝ)) (hbU : (b : ℝ) ≤ cb + d)
    (hcL : cc ≤ (c : ℝ)) (hcU : (c : ℝ) ≤ cc + d) :
    (ca + 2 * cb + cc) / 4 ≤ (((a + 2 * b + c + 3) / 4 : ℕ) : ℝ) ∧
    (((a + 2 * b + c + 3) / 4 : ℕ) : ℝ) ≤ (ca + 2 * cb + cc) / 4 + (d + 1) := by
  have hnat1 : a + 2 * b + c ≤ 4 * ((a + 2 * b + c + 3) / 4) := by omega
  have hnat2 : 4 * ((a + 2 * b + c + 3) / 4) ≤ a + 2 * b + c + 3 := by omega
  have hr1 : (a : ℝ) + 2 * (b : ℝ) + (c : ℝ) ≤ 4 * (((a + 2 * b + c + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat1
  have hr2 : 4 * (((a + 2 * b + c + 3) / 4 : ℕ) : ℝ) ≤ (a : ℝ) + 2 * (b : ℝ) + (c : ℝ) + 3 := by exact_mod_cast hnat2
  constructor <;> linarith

lemma splitHalf_exact_lanes (k : Idx) (right : Bool) {P : ℕ} {c : ℕ → ℝ} {d : ℝ}
    (hbound : ∀ i, lane P i ≤ SCALE)
    (happrox : ∀ i < N3, c i ≤ (lane P i : ℝ) ∧ (lane P i : ℝ) ≤ c i + d) :
    ∀ i < N3,
      exactSplit k right c i ≤ (lane (splitHalf (getAx k.val) right P) i : ℝ) ∧
      (lane (splitHalf (getAx k.val) right P) i : ℝ) ≤ exactSplit k right c i + (d + 1) := by
  have hsh := (splitHalf_sound k right hbound).2.2.1
  intro i hiN
  obtain ⟨hdig_b, hi_eq, hbN⟩ := base_dig_eq k i
  set s := pow3 k.val
  set b := i - dig k.val i * s
  have hbN' : b < N3 := hbN hiN
  have h1N : b + s < N3 := by simpa using shift_lt_N3 (k := k) (r := 1) (by omega) hbN' hdig_b
  have h2N : b + 2 * s < N3 := shift_lt_N3 (k := k) (r := 2) (by omega) hbN' hdig_b
  have hsp := hsh b hbN' hdig_b
  have hdlt : dig k.val i < 3 := Nat.mod_lt _ (by omega)
  have ha := happrox b hbN'
  have hb := happrox (b + s) h1N
  have hc := happrox (b + 2 * s) h2N
  have hd_cases : dig k.val i = 0 ∨ dig k.val i = 1 ∨ dig k.val i = 2 := by omega
  rcases hd_cases with hd | hd | hd
  · have hi_b : i = b := by rw [hi_eq, hd]; simp
    have hsub : b - 0 * pow3 k.val = b := by omega
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      unfold exactSplit; simp only [Bool.false_eq_true, ↓reduceIte, hd]
      rw [hi_b, hsub, hsp.1]; constructor <;> linarith
    · simp only [↓reduceIte] at hsp
      unfold exactSplit; simp only [↓reduceIte, hd]
      rw [hi_b, hsub, hsp.1]
      exact nat_div4_ceil_bounds _ _ _ _ _ _ d ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
  · have hi_b : i = b + s := by rw [hi_eq, hd]; ring
    have hsub : b + s - 1 * pow3 k.val = b := by omega
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      unfold exactSplit; simp only [Bool.false_eq_true, ↓reduceIte, hd]
      rw [hi_b, hsub, hsp.2.1]
      exact nat_div2_ceil_bounds _ _ _ _ d ha.1 ha.2 hb.1 hb.2
    · simp only [↓reduceIte] at hsp
      unfold exactSplit; simp only [↓reduceIte, hd]
      rw [hi_b, hsub, hsp.2.1]
      exact nat_div2_ceil_bounds _ _ _ _ d hb.1 hb.2 hc.1 hc.2
  · have hi_b : i = b + 2 * s := by rw [hi_eq, hd]
    have hsub : b + 2 * s - 2 * pow3 k.val = b := by omega
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      unfold exactSplit; simp only [Bool.false_eq_true, ↓reduceIte, hd]
      rw [hi_b, hsub, hsp.2.2]
      exact nat_div4_ceil_bounds _ _ _ _ _ _ d ha.1 ha.2 hb.1 hb.2 hc.1 hc.2
    · simp only [↓reduceIte] at hsp
      unfold exactSplit; simp only [↓reduceIte, hd]
      rw [hi_b, hsub, hsp.2.2]; constructor <;> linarith

/-! ### Multilinear Basis & Exact Split -/

def B2n (n z : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, if z.testBit k.val then t k else 1 - t k

def evalMLn (n : ℕ) (c : ℕ → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ z ∈ Finset.range (2 ^ n), c z * B2n n z t

def evalMLReal (c : ℕ → ℝ) (t : Fin 10 → ℝ) : ℝ := evalMLn 10 c t

def evalML (M : ℕ) (t : Fin 10 → ℝ) : ℝ := evalMLReal (fun z => (lane M z : ℝ)) t

lemma B2n_nonneg (n z : ℕ) {t : Fin n → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    0 ≤ B2n n z t := by
  unfold B2n
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact (ht k).1
  · linarith [(ht k).2]

private lemma testBit_add_pow2_lt {n z k : ℕ} (hk : k < n) :
    (z + 2 ^ n).testBit k = z.testBit k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hpow : 2 ^ (k + m + 1) = 2 ^ k * (2 * 2 ^ m) := by
    rw [show k + m + 1 = k + 1 + m by omega, pow_add, pow_succ]; ring
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  have hmod : (z / 2 ^ k + 2 * 2 ^ m) % 2 = (z / 2 ^ k) % 2 := by omega
  simp [Nat.and_comm 1, Nat.and_one_is_mod, hmod]

private lemma testBit_add_pow2_eq {n z : ℕ} (hz : z < 2 ^ n) :
    (z + 2 ^ n).testBit n = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
    show z + 2 ^ n = z + 2 ^ n * 1 by ring,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
    Nat.div_eq_of_lt hz, Nat.zero_add]
  rfl

lemma B2n_succ_lo {n z : ℕ} (hz : z < 2 ^ n) (t : Fin (n + 1) → ℝ) :
    B2n (n + 1) z t = B2n n z (fun k => t k.castSucc) * (1 - t (Fin.last n)) := by
  unfold B2n
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.testBit_lt_two_pow hz, Bool.false_eq_true, ↓reduceIte]

lemma B2n_succ_hi {n z : ℕ} (hz : z < 2 ^ n) (t : Fin (n + 1) → ℝ) :
    B2n (n + 1) (z + 2 ^ n) t = B2n n z (fun k => t k.castSucc) * t (Fin.last n) := by
  unfold B2n
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, testBit_add_pow2_eq hz, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [testBit_add_pow2_lt k.isLt]

lemma B2n_sum_one : ∀ (n : ℕ) (t : Fin n → ℝ), ∑ z ∈ Finset.range (2 ^ n), B2n n z t = 1
  | 0, _ => by simp [B2n]
  | n + 1, t => by
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ z ∈ Finset.range (2 ^ n), B2n (n + 1) z t =
        (∑ z ∈ Finset.range (2 ^ n), B2n n z (fun k => t k.castSucc)) * (1 - t (Fin.last n)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz => B2n_succ_lo (Finset.mem_range.mp hz) t
    have h2 : ∑ z ∈ Finset.range (2 ^ n), B2n (n + 1) (2 ^ n + z) t =
        (∑ z ∈ Finset.range (2 ^ n), B2n n z (fun k => t k.castSucc)) * t (Fin.last n) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz => by
        rw [Nat.add_comm (2 ^ n) z]; exact B2n_succ_hi (Finset.mem_range.mp hz) t
    rw [h1, h2, B2n_sum_one n (fun k => t k.castSucc)]
    ring

lemma evalMLReal_mono {c₁ c₂ : ℕ → ℝ} {t : Fin 10 → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (h : ∀ z < N2, c₁ z ≤ c₂ z) :
    evalMLReal c₁ t ≤ evalMLReal c₂ t := by
  unfold evalMLReal evalMLn
  apply Finset.sum_le_sum
  intro z hz
  exact mul_le_mul_of_nonneg_right (h z (by simpa [N2] using Finset.mem_range.mp hz)) (B2n_nonneg 10 z ht)

lemma evalMLReal_const (a : ℝ) (t : Fin 10 → ℝ) :
    evalMLReal (fun _ => a) t = a := by
  unfold evalMLReal evalMLn
  rw [← Finset.mul_sum, B2n_sum_one 10 t, mul_one]

lemma evalMLReal_add (c₁ c₂ : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalMLReal (fun z => c₁ z + c₂ z) t = evalMLReal c₁ t + evalMLReal c₂ t := by
  unfold evalMLReal evalMLn; simp_rw [add_mul, Finset.sum_add_distrib]

lemma evalMLReal_scale (a : ℝ) (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalMLReal (fun z => a * c z) t = a * evalMLReal c t := by
  unfold evalMLReal evalMLn; simp_rw [mul_assoc, ← Finset.mul_sum]

lemma evalML_initML (M : ℕ) (t : Fin 10 → ℝ) :
    evalML (initML M) t = (SCALE : ℝ) * maskAvg 10 M t := by
  unfold evalML evalMLReal evalMLn maskAvg B2n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hzN : z < N2 := by simpa [N2] using Finset.mem_range.mp hz
  dsimp only
  rw [lane_initML]
  by_cases htb : M.testBit z
  · simp [hzN, htb]
  · simp [hzN, htb]

def exactSplitML (k : Idx) (right : Bool) (c : ℕ → ℝ) (z : ℕ) : ℝ :=
  let s := 2 ^ k.val
  if (z / s) % 2 = 0 then
    if right then (c z + c (z + s)) / 2 else c z
  else
    let b := z - s
    if right then c z else (c b + c z) / 2

private lemma testBit_eq_div_mod2 (z k : ℕ) : z.testBit k = ((z / 2 ^ k) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ k) with h | h <;> simp [h]

private lemma bit0_add_lt_N2 {k : Idx} {z : ℕ} (hz : z < N2) (hb0 : (z / 2 ^ k.val) % 2 = 0) :
    z + 2 ^ k.val < N2 := by
  have hs := Nat.two_pow_pos k.val
  obtain ⟨Q, hQ⟩ := pow2_dvd_pow2 k.isLt
  have h2Q : 2 * Q * 2 ^ k.val = N2 := by rw [show N2 = 2 ^ 10 from rfl, hQ]; ring
  have hq : z / 2 ^ k.val < 2 * Q :=
    (Nat.div_lt_iff_lt_mul hs).mpr (by rw [h2Q]; exact hz)
  have hle : z / 2 ^ k.val + 1 < 2 * Q := by omega
  have hz_eq := (Nat.div_add_mod z (2 ^ k.val)).symm
  have hrm := Nat.mod_lt z hs
  have hmul : (z / 2 ^ k.val + 1) * 2 ^ k.val + 2 ^ k.val ≤ N2 := by
    rw [← h2Q]
    have : (z / 2 ^ k.val + 1) + 1 ≤ 2 * Q := by omega
    calc (z / 2 ^ k.val + 1) * 2 ^ k.val + 2 ^ k.val = ((z / 2 ^ k.val + 1) + 1) * 2 ^ k.val := by ring
      _ ≤ 2 * Q * 2 ^ k.val := Nat.mul_le_mul_right _ this
  calc z + 2 ^ k.val = 2 ^ k.val * (z / 2 ^ k.val) + z % 2 ^ k.val + 2 ^ k.val := by
        conv_lhs => rw [hz_eq]
    _ = (z / 2 ^ k.val + 1) * 2 ^ k.val + z % 2 ^ k.val := by ring
    _ < (z / 2 ^ k.val + 1) * 2 ^ k.val + 2 ^ k.val := by omega
    _ ≤ N2 := hmul

private lemma add_self_div_eq (z s : ℕ) (hs : 0 < s) : (z + s) / s = z / s + 1 := by
  have := Nat.add_mul_div_right z 1 hs
  simpa using this

private lemma sum_N2_group (k : Idx) (f : ℕ → ℝ) :
    ∑ z ∈ Finset.range N2, f z =
      ∑ z ∈ (Finset.range N2).filter (fun z => (z / 2 ^ k.val) % 2 = 0),
        (f z + f (z + 2 ^ k.val)) := by
  set s := 2 ^ k.val
  set S0 := (Finset.range N2).filter (fun z => (z / s) % 2 = 0)
  set S1 := S0.image (fun z => z + s)
  have hs_pos : 0 < s := Nat.two_pow_pos k.val
  have hpart : Finset.range N2 = S0 ∪ S1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image, S0, S1]
    constructor
    · intro hx
      rcases Nat.mod_two_eq_zero_or_one (x / s) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · right
        have hxs : s ≤ x := by
          have hge1 : 1 ≤ x / s := Nat.pos_of_ne_zero fun h => by rw [h] at h1; simp at h1
          have : 1 * s ≤ x := (Nat.le_div_iff_mul_le hs_pos).mp hge1
          omega
        refine ⟨x - s, ⟨by omega, ?_⟩, Nat.sub_add_cancel hxs⟩
        have hdiv : (x - s) / s + 1 = x / s := by
          have h1' := add_self_div_eq (x - s) s hs_pos
          rw [Nat.sub_add_cancel hxs] at h1'; exact h1'.symm
        omega
    · rintro (⟨hx, _⟩ | ⟨z, ⟨hz, hb0⟩, rfl⟩)
      · exact hx
      · exact bit0_add_lt_N2 hz hb0
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    have hb0 : (x / s) % 2 = 0 := (Finset.mem_filter.mp hx0).2
    obtain ⟨z, hz0, rfl⟩ := Finset.mem_image.mp hx1
    have hzb0 : (z / s) % 2 = 0 := (Finset.mem_filter.mp hz0).2
    have hdiv := add_self_div_eq z s hs_pos
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_add_distrib]

private lemma testBit_add_bit0 {k : Idx} {z : ℕ} (hb0 : (z / 2 ^ k.val) % 2 = 0) (j : Idx) :
    (z + 2 ^ k.val).testBit j.val = if j = k then true else z.testBit j.val := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, testBit_eq_div_mod2]
    rw [add_self_div_eq z (2 ^ j.val) (Nat.two_pow_pos j.val)]
    simp [show (z / 2 ^ j.val + 1) % 2 = 1 by omega]
  · rw [if_neg hjk]
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
      have hpow : 2 ^ k.val = 2 ^ j.val * (2 * 2 ^ m) := by
        rw [show k.val = j.val + 1 + m by omega, pow_add, pow_succ]; ring
      rw [testBit_eq_div_mod2, testBit_eq_div_mod2, hpow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val)]
      simp [show (z / 2 ^ j.val + 2 * 2 ^ m) % 2 = (z / 2 ^ j.val) % 2 by omega]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hgt
      have hpow : 2 ^ j.val = 2 ^ k.val * (2 * 2 ^ m) := by
        rw [show j.val = k.val + 1 + m by omega, pow_add, pow_succ]; ring
      have hdiv : (z + 2 ^ k.val) / 2 ^ j.val = z / 2 ^ j.val := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          add_self_div_eq z (2 ^ k.val) (Nat.two_pow_pos k.val)]
        obtain ⟨q, hq⟩ : ∃ q, z / 2 ^ k.val = 2 * q := ⟨(z / 2 ^ k.val) / 2, by omega⟩
        rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [testBit_eq_div_mod2, testBit_eq_div_mod2, hdiv]

lemma evalMLReal_exactSplitML (k : Idx) (right : Bool) (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalMLReal (exactSplitML k right c) t = evalMLReal c (halfSub k right t) := by
  unfold evalMLReal evalMLn
  rw [show (2 ^ 10 : ℕ) = N2 from rfl, sum_N2_group k, sum_N2_group k]
  apply Finset.sum_congr rfl
  intro z hz
  have hb0 : (z / 2 ^ k.val) % 2 = 0 := (Finset.mem_filter.mp hz).2
  set s := 2 ^ k.val
  have hdiv : (z + s) / s = z / s + 1 := add_self_div_eq z s (Nat.two_pow_pos k.val)
  have hb1 : ((z + s) / s) % 2 ≠ 0 := by omega
  have h0 : exactSplitML k right c z = if right then (c z + c (z + s)) / 2 else c z := by
    unfold exactSplitML; rw [if_pos hb0]
  have h1 : exactSplitML k right c (z + s) = if right then c (z + s) else (c z + c (z + s)) / 2 := by
    unfold exactSplitML; dsimp only; rw [if_neg hb1]; rw [Nat.add_sub_cancel]
  have hzk : z.testBit k.val = false := by rw [testBit_eq_div_mod2, hb0]; rfl
  have hrest : ∀ u : Fin 10 → ℝ,
      B2n 10 z u = (1 - u k) * ∏ j ∈ Finset.univ.erase k, (if z.testBit j.val then u j else 1 - u j) ∧
      B2n 10 (z + s) u = u k * ∏ j ∈ Finset.univ.erase k, (if z.testBit j.val then u j else 1 - u j) := by
    intro u
    constructor
    · unfold B2n; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; simp only [hzk, Bool.false_eq_true, ↓reduceIte]
    · unfold B2n; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [s, testBit_add_bit0 hb0 k, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp only [s, testBit_add_bit0 hb0 j, hne, ↓reduceIte]
  have hprod_eq :
      ∏ j ∈ Finset.univ.erase k, (if z.testBit j.val then halfSub k right t j else 1 - halfSub k right t j) =
      ∏ j ∈ Finset.univ.erase k, (if z.testBit j.val then t j else 1 - t j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [halfSub, hne]
  rw [h0, h1, (hrest t).1, (hrest t).2, (hrest (halfSub k right t)).1, (hrest (halfSub k right t)).2, hprod_eq]
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, halfSub] <;> ring

lemma splitML_sound (k : Idx) (right : Bool) {M : ℕ}
    (hbound : ∀ z, lane M z ≤ SCALE) :
    (∀ z ≥ N2, lane (splitML (getAx2 k.val) right M) z = 0) ∧
    (∀ z, lane (splitML (getAx2 k.val) right M) z ≤ SCALE) ∧
    (∀ z < N2, (z / 2 ^ k.val) % 2 = 0 →
      let s := 2 ^ k.val
      let Q := splitML (getAx2 k.val) right M
      if right then
        lane Q z = (lane M z + lane M (z + s) + 1) / 2 ∧
        lane Q (z + s) = lane M (z + s)
      else
        lane Q z = lane M z ∧
        lane Q (z + s) = (lane M z + lane M (z + s) + 1) / 2) := by
  rw [getAx2_eq]
  set ax := mkAxis2 k.val
  set s := 2 ^ k.val
  have hs_eq : ax.s2 = W * s := by simp [ax, mkAxis2, s, Nat.shiftLeft_eq]
  have hk10 : k.val < 10 := k.isLt
  have hlt32 : (1 <<< 32) - 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hlt27 : (1 <<< 27) - 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hlt1  : 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hm0 : ∀ i, lane ax.m0 i = if i < N2 ∧ (i / s) % 2 = 0 then (1 <<< 32) - 1 else 0 :=
    lane_buildBit0 hk10 hlt32
  have hm1 : ∀ i, lane ax.m1 i = if s ≤ i ∧ i - s < N2 ∧ ((i - s) / s) % 2 = 0 then (1 <<< 32) - 1 else 0 := fun i => by
    change lane (ax.m0 <<< ax.s2) i = _
    rw [hs_eq, lane_shiftLeft, hm0]
    by_cases h : s ≤ i <;> simp [h]
  have hone0 : ∀ i, lane ax.one0 i = if i < N2 ∧ (i / s) % 2 = 0 then 1 else 0 :=
    lane_buildBit0 hk10 hlt1
  have hval0 : ∀ i, lane ax.val0 i = if i < N2 ∧ (i / s) % 2 = 0 then (1 <<< 27) - 1 else 0 :=
    lane_buildBit0 hk10 hlt27
  set c0 := M &&& ax.m0
  set c1 := (M &&& ax.m1) >>> ax.s2
  set mid := ((c0 + c1 + ax.one0) >>> 1) &&& ax.val0
  have hc0 : ∀ i, lane c0 i = if i < N2 ∧ (i / s) % 2 = 0 then lane M i else 0 := fun i => by
    rw [lane_land, hm0]
    by_cases h : i < N2 ∧ (i / s) % 2 = 0
    · rw [if_pos h, if_pos h, show (1 <<< 32) - 1 = 2 ^ W - 1 by rw [two_pow_W_eq]; decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt M i)]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have hc1 : ∀ i, lane c1 i = if i < N2 ∧ (i / s) % 2 = 0 then lane M (i + s) else 0 := fun i => by
    change lane ((M &&& ax.m1) >>> ax.s2) i = _
    rw [hs_eq, lane_shiftRight_lanes, lane_land, hm1]
    have hge : s ≤ i + s := Nat.le_add_left s i
    simp only [hge, Nat.add_sub_cancel, true_and]
    by_cases h : i < N2 ∧ (i / s) % 2 = 0
    · rw [if_pos h, if_pos h, show (1 <<< 32) - 1 = 2 ^ W - 1 by rw [two_pow_W_eq]; decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt M (i + s))]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have hb_c01 : ∀ i, lane c0 i + lane c1 i < 2 ^ W := fun i => by
    rw [hc0, hc1]; split_ifs
    · have := hbound i; have := hbound (i + s); rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
    · rw [two_pow_W_eq]; omega
  have hb_add : ∀ i, lane (c0 + c1) i + lane ax.one0 i < 2 ^ W := fun i => by
    rw [lane_add_of_bound hb_c01, hc0, hc1, hone0]; split_ifs
    · have := hbound i; have := hbound (i + s); rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
    · rw [two_pow_W_eq]; omega
  have hmid : ∀ i, lane mid i =
      if i < N2 ∧ (i / s) % 2 = 0 then (lane M i + lane M (i + s) + 1) / 2 else 0 := fun i => by
    change lane (((c0 + c1 + ax.one0) >>> 1) &&& ax.val0) i = _
    rw [lane_land, hval0]
    by_cases h : i < N2 ∧ (i / s) % 2 = 0
    · rw [if_pos h, if_pos h]
      have hlo : lane (c0 + c1 + ax.one0) i < 2 ^ (27 + 1) := by
        rw [lane_add_of_bound hb_add, lane_add_of_bound hb_c01, hc0, hc1, hone0, if_pos h, if_pos h, if_pos h]
        have := hbound i; have := hbound (i + s); rw [SCALE_eq] at *; omega
      rw [lane_shiftRight_masked_gen (by decide) hlo,
        lane_add_of_bound hb_add, lane_add_of_bound hb_c01, hc0, hc1, hone0, if_pos h, if_pos h, if_pos h, pow_one]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have hshift_c1 : ∀ i, lane (c1 <<< ax.s2) i =
      if i < N2 ∧ (i / s) % 2 = 1 then lane M i else 0 := fun i => by
    rw [hs_eq, lane_shiftLeft, hc1]
    by_cases hle : s ≤ i
    · rw [if_pos hle, Nat.sub_add_cancel hle]
      have hdiv : (i - s) / s + 1 = i / s := by
        have h1' := add_self_div_eq (i - s) s (Nat.two_pow_pos k.val)
        rw [Nat.sub_add_cancel hle] at h1'; exact h1'.symm
      by_cases hcond : i - s < N2 ∧ ((i - s) / s) % 2 = 0
      · have hiN : i < N2 := by
          have := bit0_add_lt_N2 hcond.1 hcond.2
          rwa [Nat.sub_add_cancel hle] at this
        have hib1 : (i / s) % 2 = 1 := by omega
        rw [if_pos hcond, if_pos ⟨hiN, hib1⟩]
      · rw [if_neg hcond]
        by_cases hi2 : i < N2 ∧ (i / s) % 2 = 1
        · exfalso; apply hcond; have := Nat.two_pow_pos k.val; exact ⟨by omega, by omega⟩
        · rw [if_neg hi2]
    · rw [if_neg hle]
      have hi0 : i / s = 0 := Nat.div_eq_of_lt (by omega)
      rw [if_neg (by omega)]
  have hshift_mid : ∀ i, lane (mid <<< ax.s2) i =
      if i < N2 ∧ (i / s) % 2 = 1 then (lane M (i - s) + lane M i + 1) / 2 else 0 := fun i => by
    rw [hs_eq, lane_shiftLeft, hmid]
    by_cases hle : s ≤ i
    · rw [if_pos hle, Nat.sub_add_cancel hle]
      have hdiv : (i - s) / s + 1 = i / s := by
        have h1' := add_self_div_eq (i - s) s (Nat.two_pow_pos k.val)
        rw [Nat.sub_add_cancel hle] at h1'; exact h1'.symm
      by_cases hcond : i - s < N2 ∧ ((i - s) / s) % 2 = 0
      · have hiN : i < N2 := by
          have := bit0_add_lt_N2 hcond.1 hcond.2
          rwa [Nat.sub_add_cancel hle] at this
        have hib1 : (i / s) % 2 = 1 := by omega
        rw [if_pos hcond, if_pos ⟨hiN, hib1⟩]
      · rw [if_neg hcond]
        by_cases hi2 : i < N2 ∧ (i / s) % 2 = 1
        · exfalso; apply hcond; have := Nat.two_pow_pos k.val; exact ⟨by omega, by omega⟩
        · rw [if_neg hi2]
    · rw [if_neg hle]
      have hi0 : i / s = 0 := Nat.div_eq_of_lt (by omega)
      rw [if_neg (by omega)]
  have hQ : ∀ i, lane (splitML ax right M) i =
      if right then
        if i < N2 ∧ (i / s) % 2 = 0 then (lane M i + lane M (i + s) + 1) / 2
        else if i < N2 ∧ (i / s) % 2 = 1 then lane M i else 0
      else
        if i < N2 ∧ (i / s) % 2 = 0 then lane M i
        else if i < N2 ∧ (i / s) % 2 = 1 then (lane M (i - s) + lane M i + 1) / 2 else 0 := fun i => by
    unfold splitML
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb : ∀ j, lane c0 j + lane (mid <<< ax.s2) j < 2 ^ W := fun j => by
        rw [hc0, hshift_mid]; split_ifs
        · omega
        · have := hbound j; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
        · have := hbound (j - s); have := hbound j; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
      change lane (c0 + (mid <<< ax.s2)) i = _
      rw [lane_add_of_bound hb, hc0, hshift_mid]
      by_cases h0 : i < N2 ∧ (i / s) % 2 = 0
      · simp [h0]
      · simp [h0]
    · simp only [↓reduceIte]
      have hb : ∀ j, lane mid j + lane (c1 <<< ax.s2) j < 2 ^ W := fun j => by
        rw [hmid, hshift_c1]; split_ifs
        · omega
        · have := hbound j; have := hbound (j + s); rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
        · have := hbound j; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
      change lane (mid + (c1 <<< ax.s2)) i = _
      rw [lane_add_of_bound hb, hmid, hshift_c1]
      by_cases h0 : i < N2 ∧ (i / s) % 2 = 0
      · simp [h0]
      · simp [h0]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz; rw [hQ z]; cases right <;> simp [show ¬(z < N2) by omega]
  · intro z; rw [hQ z]; cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
    · have := hbound z; omega
    · have := hbound (z - s); have := hbound z; omega
    · omega
    · have := hbound z; have := hbound (z + s); omega
    · have := hbound z; omega
    · omega
  · intro z hz hb0
    have hzs : z + s < N2 := bit0_add_lt_N2 hz hb0
    have hb1 : ((z + s) / s) % 2 = 1 := by
      have hdiv := add_self_div_eq z s (Nat.two_pow_pos k.val)
      omega
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hQ z, hQ (z + s)]; simp [hz, hb0, hzs, hb1]
    · simp only [↓reduceIte]
      rw [hQ z, hQ (z + s)]; simp [hz, hb0, hzs, hb1]

lemma splitML_exact_lanes (k : Idx) (right : Bool) {M : ℕ} {c : ℕ → ℝ} {d : ℝ}
    (hbound : ∀ z, lane M z ≤ SCALE)
    (happrox : ∀ z < N2, c z ≤ (lane M z : ℝ) ∧ (lane M z : ℝ) ≤ c z + d) :
    ∀ z < N2,
      exactSplitML k right c z ≤ (lane (splitML (getAx2 k.val) right M) z : ℝ) ∧
      (lane (splitML (getAx2 k.val) right M) z : ℝ) ≤ exactSplitML k right c z + (d + 1) := by
  have hsp := (splitML_sound k right hbound).2.2
  intro z hzN
  set s := 2 ^ k.val
  rcases Nat.mod_two_eq_zero_or_one (z / s) with hb0 | hb1
  · have hzs : z + s < N2 := bit0_add_lt_N2 hzN hb0
    have h1 := hsp z hzN hb0
    have ha := happrox z hzN
    have hb := happrox (z + s) hzs
    unfold exactSplitML
    simp only [hb0, ↓reduceIte, s]
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [h1.1]; constructor <;> linarith
    · simp only [↓reduceIte] at h1 ⊢
      rw [h1.1]; exact nat_div2_ceil_bounds _ _ _ _ d ha.1 ha.2 hb.1 hb.2
  · have hs_pos : 0 < s := Nat.two_pow_pos k.val
    have hzs : s ≤ z := by
      have hge1 : 1 ≤ z / s := Nat.pos_of_ne_zero fun h => by rw [h] at hb1; simp at hb1
      have : 1 * s ≤ z := (Nat.le_div_iff_mul_le hs_pos).mp hge1
      omega
    have hb0 : ((z - s) / s) % 2 = 0 := by
      have hdiv : (z - s) / s + 1 = z / s := by
        have h1' := add_self_div_eq (z - s) s hs_pos
        rw [Nat.sub_add_cancel hzs] at h1'; exact h1'.symm
      omega
    have h1 := hsp (z - s) (by omega) hb0
    dsimp only at h1
    rw [Nat.sub_add_cancel hzs] at h1
    have ha := happrox (z - s) (by omega)
    have hb := happrox z hzN
    unfold exactSplitML
    simp only [show (z / s) % 2 ≠ 0 by omega, ↓reduceIte, s]
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [h1.2]; exact nat_div2_ceil_bounds _ _ _ _ d ha.1 ha.2 hb.1 hb.2
    · simp only [↓reduceIte] at h1 ⊢
      rw [h1.2]; constructor <;> linarith

/-! ## 4. Exact Real Lift `exactLift3Aux` & SWAR `lift3Aux_sound` -/

def evalPnReal (n : ℕ) (c : ℕ → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∑ idx ∈ Finset.range (pow3 n), c idx * Bn n idx t

lemma evalReal_eq_evalPnReal (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal c t = evalPnReal 10 c t := by
  unfold evalReal evalPnReal
  have hN3 : N3 = pow3 10 := rfl
  rw [hN3]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  rw [Bn_eq_prod 10 idx (Finset.mem_range.mp hidx) t]; rfl

def exactLift3Aux : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, c, i => if i = 0 then c 0 else 0
  | n + 1, c, i =>
    let half := 2 ^ n
    let p3 := pow3 n
    let a0 := exactLift3Aux n c
    let a2 := exactLift3Aux n (fun z => c (z + half))
    if i < p3 then a0 i
    else if i < 2 * p3 then (a0 (i - p3) + a2 (i - p3)) / 2
    else if i < 3 * p3 then a2 (i - 2 * p3)
    else 0

def exactLift3 (c : ℕ → ℝ) : ℕ → ℝ := exactLift3Aux 10 c

lemma exactLift3Aux_bounds : ∀ (n : ℕ) (c : ℕ → ℝ) (lo hi : ℝ),
    (∀ z < 2 ^ n, lo ≤ c z ∧ c z ≤ hi) →
    ∀ i < pow3 n, lo ≤ exactLift3Aux n c i ∧ exactLift3Aux n c i ≤ hi
  | 0, c, lo, hi, hc, i, hi_lt => by
    simp only [pow3] at hi_lt
    have : i = 0 := by omega
    subst this; simpa [exactLift3Aux] using hc 0 (by omega)
  | n + 1, c, lo, hi, hc, i, hi_lt => by
    simp only [exactLift3Aux]
    have h0 := exactLift3Aux_bounds n c lo hi (fun z hz => hc z (by rw [pow_succ]; omega))
    have h2 := exactLift3Aux_bounds n (fun z => c (z + 2 ^ n)) lo hi
      (fun z hz => hc (z + 2 ^ n) (by rw [pow_succ]; omega))
    simp only [pow3] at hi_lt
    by_cases h1 : i < pow3 n
    · rw [if_pos h1]; exact h0 i h1
    · rw [if_neg h1]
      by_cases h2' : i < 2 * pow3 n
      · rw [if_pos h2']
        have ha := h0 (i - pow3 n) (by omega)
        have hb := h2 (i - pow3 n) (by omega)
        constructor <;> linarith
      · rw [if_neg h2', if_pos hi_lt]
        exact h2 (i - 2 * pow3 n) (by omega)

lemma evalPnReal_exactLift3Aux : ∀ (n : ℕ) (c : ℕ → ℝ) (t : Fin n → ℝ),
    evalPnReal n (exactLift3Aux n c) t = evalMLn n c t
  | 0, c, t => by simp [evalPnReal, evalMLn, pow3, exactLift3Aux, Bn, B2n]
  | n + 1, c, t => by
    unfold evalPnReal evalMLn
    have hp3_pos := pow3_pos n
    have hsplit : Finset.range (pow3 (n + 1)) =
        Finset.range (pow3 n) ∪
        ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) ∪
        ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, pow3]
      constructor
      · intro hx
        by_cases h1 : x < pow3 n
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : x < 2 * pow3 n
          · exact Or.inl (Or.inr ⟨x - pow3 n, by omega, by omega⟩)
          · exact Or.inr ⟨x - 2 * pow3 n, by omega, by omega⟩
      · rintro ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) <;> omega
    have hd01 : Disjoint (Finset.range (pow3 n)) ((Finset.range (pow3 n)).image (fun i => i + pow3 n)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2; obtain ⟨y, _, rfl⟩ := hx2; omega
    have hd012 : Disjoint (Finset.range (pow3 n) ∪ ((Finset.range (pow3 n)).image (fun i => i + pow3 n)))
        ((Finset.range (pow3 n)).image (fun i => i + 2 * pow3 n)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx1 hx2
      obtain ⟨y, _, rfl⟩ := hx2; rcases hx1 with h | ⟨z, hz, heq⟩ <;> omega
    rw [hsplit, Finset.sum_union hd012, Finset.sum_union hd01,
      Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
    set u := t (Fin.last n)
    set t' : Fin n → ℝ := fun k => t k.castSucc
    have hs0 : ∑ i ∈ Finset.range (pow3 n), exactLift3Aux (n + 1) c i * Bn (n + 1) i t =
        evalPnReal n (exactLift3Aux n c) t' * bern2 0 u := by
      unfold evalPnReal; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      simp only [exactLift3Aux, hi', ↓reduceIte, Bn, Nat.mod_eq_of_lt hi', Nat.div_eq_of_lt hi', u, t']
      ring
    have hs1 : ∑ i ∈ Finset.range (pow3 n), exactLift3Aux (n + 1) c (i + pow3 n) * Bn (n + 1) (i + pow3 n) t =
        ((evalPnReal n (exactLift3Aux n c) t' + evalPnReal n (exactLift3Aux n (fun z => c (z + 2 ^ n))) t') / 2) * bern2 1 u := by
      unfold evalPnReal
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hmod : (i + pow3 n) % pow3 n = i := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      have hdiv : (i + pow3 n) / pow3 n = 1 := by
        rw [show i + pow3 n = i + 1 * pow3 n by ring, Nat.add_mul_div_right _ _ hp3_pos,
          Nat.div_eq_of_lt hi', Nat.zero_add]
      simp only [exactLift3Aux, show ¬(i + pow3 n < pow3 n) by omega,
        show i + pow3 n < 2 * pow3 n by omega, Nat.add_sub_cancel, ↓reduceIte, Bn, hmod, hdiv, u, t']
      ring
    have hs2 : ∑ i ∈ Finset.range (pow3 n), exactLift3Aux (n + 1) c (i + 2 * pow3 n) * Bn (n + 1) (i + 2 * pow3 n) t =
        evalPnReal n (exactLift3Aux n (fun z => c (z + 2 ^ n))) t' * bern2 2 u := by
      unfold evalPnReal; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hmod : (i + 2 * pow3 n) % pow3 n = i := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
      have hdiv : (i + 2 * pow3 n) / pow3 n = 2 := by
        rw [Nat.add_mul_div_right _ _ hp3_pos, Nat.div_eq_of_lt hi', Nat.zero_add]
      simp only [exactLift3Aux, show ¬(i + 2 * pow3 n < pow3 n) by omega,
        show ¬(i + 2 * pow3 n < 2 * pow3 n) by omega,
        show i + 2 * pow3 n < 3 * pow3 n by omega, Nat.add_sub_cancel, ↓reduceIte, Bn, hmod, hdiv, u, t']
      ring
    rw [hs0, hs1, hs2, evalPnReal_exactLift3Aux n c t', evalPnReal_exactLift3Aux n (fun z => c (z + 2 ^ n)) t']
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hml0 : ∑ z ∈ Finset.range (2 ^ n), c z * B2n (n + 1) z t = evalMLn n c t' * (1 - u) := by
      unfold evalMLn; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [B2n_succ_lo (Finset.mem_range.mp hz) t]; simp only [u, t']; ring
    have hml1 : ∑ z ∈ Finset.range (2 ^ n), c (2 ^ n + z) * B2n (n + 1) (2 ^ n + z) t =
        evalMLn n (fun z => c (z + 2 ^ n)) t' * u := by
      unfold evalMLn; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Nat.add_comm (2 ^ n) z, B2n_succ_hi (Finset.mem_range.mp hz) t]; simp only [u, t']; ring
    rw [hml0, hml1]; simp only [bern2]; ring

lemma evalReal_exactLift3 (c : ℕ → ℝ) (t : Fin 10 → ℝ) :
    evalReal (exactLift3 c) t = evalMLReal c t := by
  rw [evalReal_eq_evalPnReal]; exact evalPnReal_exactLift3Aux 10 c t

lemma lift3Aux_sound : ∀ (n : ℕ) (_ : n ≤ 10) (M : ℕ) (c : ℕ → ℝ) (d : ℝ),
    0 ≤ d →
    (∀ z ≥ 2 ^ n, lane M z = 0) →
    (∀ z, lane M z ≤ 2 ^ 27) →
    (∀ z < 2 ^ n, c z ≤ (lane M z : ℝ) ∧ (lane M z : ℝ) ≤ c z + d) →
    (∀ i ≥ pow3 n, lane (lift3Aux n M) i = 0) ∧
    (∀ i, lane (lift3Aux n M) i ≤ 2 ^ 27) ∧
    (∀ i < pow3 n, exactLift3Aux n c i ≤ (lane (lift3Aux n M) i : ℝ) ∧
      (lane (lift3Aux n M) i : ℝ) ≤ exactLift3Aux n c i + (d + (n : ℝ)))
  | 0, _, M, c, d, _, hzero, hbound, happrox => by
    refine ⟨?_, hbound, ?_⟩
    · intro i hi; exact hzero i (by simpa [pow3] using hi)
    · intro i hi
      simp only [pow3] at hi; have : i = 0 := by omega
      subst this; simpa [lift3Aux, exactLift3Aux] using happrox 0 (by omega)
  | n + 1, hn, M, c, d, hd0, hzero, hbound, happrox => by
    unfold lift3Aux
    by_cases hM : M = 0
    · subst hM
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨fun i _ => lane_zero i, fun i => by rw [lane_zero]; omega, fun i hi => ?_⟩
      rw [lane_zero, Nat.cast_zero]
      have hcb : ∀ z < 2 ^ (n + 1), -d ≤ c z ∧ c z ≤ 0 := fun z hz => by
        have h := happrox z hz; rw [lane_zero, Nat.cast_zero] at h; constructor <;> linarith
      have hb := exactLift3Aux_bounds (n + 1) c (-d) 0 hcb i hi
      have hn_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      constructor <;> linarith
    · have hMb : (M == 0) = false := beq_false_of_ne hM
      rw [hMb]; simp only [Bool.false_eq_true, ↓reduceIte]
      set half := 1 <<< n
      have hhalf : half = 2 ^ n := by simp [half, Nat.shiftLeft_eq]
      set M0 := M &&& ((1 <<< (W * half)) - 1)
      set M1 := M >>> (W * half)
      have hM0_lane : ∀ z, lane M0 z = if z < 2 ^ n then lane M z else 0 := fun z => by
        simpa [M0, hhalf] using lane_loMask (2 ^ n) M z
      have hM1_lane : ∀ z, lane M1 z = lane M (z + 2 ^ n) := fun z => by
        simpa [M1, hhalf] using lane_shiftRight_lanes (2 ^ n) M z
      have ih0 := lift3Aux_sound n (by omega) M0 c d hd0
        (fun z hz => by rw [hM0_lane, if_neg (by omega)])
        (fun z => by rw [hM0_lane]; split_ifs; exact hbound z; omega)
        (fun z hz => by rw [hM0_lane, if_pos hz]; exact happrox z (by rw [pow_succ]; omega))
      have ih1 := lift3Aux_sound n (by omega) M1 (fun z => c (z + 2 ^ n)) d hd0
        (fun z hz => by rw [hM1_lane]; exact hzero (z + 2 ^ n) (by rw [pow_succ]; omega))
        (fun z => by rw [hM1_lane]; exact hbound (z + 2 ^ n))
        (fun z hz => by rw [hM1_lane]; exact happrox (z + 2 ^ n) (by rw [pow_succ]; omega))
      set A0 := lift3Aux n M0
      set A2 := lift3Aux n M1
      set A1 := ((A0 + A2 + getB3One n) >>> 1) &&& getB3M28 n
      have hone : ∀ i, lane (getB3One n) i = if i < pow3 n then 1 else 0 := by
        rw [getB3One_eq (by omega)]; exact lane_buildAllN (by rw [two_pow_W_eq]; decide)
      have hm28 : ∀ i, lane (getB3M28 n) i = if i < pow3 n then (1 <<< 28) - 1 else 0 := by
        rw [getB3M28_eq (by omega)]; exact lane_buildAllN (by rw [two_pow_W_eq]; decide)
      have hb02 : ∀ i, lane A0 i + lane A2 i < 2 ^ W := fun i => by
        have := ih0.2.1 i; have := ih1.2.1 i; rw [two_pow_W_eq]; omega
      have hb_one : ∀ i, lane (A0 + A2) i + lane (getB3One n) i < 2 ^ W := fun i => by
        rw [lane_add_of_bound hb02, hone]; have := ih0.2.1 i; have := ih1.2.1 i
        split_ifs <;> rw [two_pow_W_eq] <;> omega
      have hA1 : ∀ i, lane A1 i = if i < pow3 n then (lane A0 i + lane A2 i + 1) / 2 else 0 := fun i => by
        change lane (((A0 + A2 + getB3One n) >>> 1) &&& getB3M28 n) i = _
        rw [lane_land, hm28]
        by_cases hi : i < pow3 n
        · rw [if_pos hi, if_pos hi]
          have hlo : lane (A0 + A2 + getB3One n) i < 2 ^ (28 + 1) := by
            rw [lane_add_of_bound hb_one, lane_add_of_bound hb02, hone, if_pos hi]
            have := ih0.2.1 i; have := ih1.2.1 i; omega
          rw [lane_shiftRight_masked_gen (by decide) hlo,
            lane_add_of_bound hb_one, lane_add_of_bound hb02, hone, if_pos hi, pow_one]
        · rw [if_neg hi, if_neg hi, Nat.and_zero]
      set p3 := pow3 n
      have hb_out1 : ∀ i, lane A0 i + lane (A1 <<< (W * p3)) i < 2 ^ W := fun i => by
        rw [lane_shiftLeft, hA1]
        by_cases hi : i < p3
        · rw [if_neg (by omega), Nat.add_zero]; exact lane_lt A0 i
        · rw [ih0.1 i (by omega), Nat.zero_add, if_pos (by omega)]
          split_ifs
          · have := ih0.2.1 (i - p3); have := ih1.2.1 (i - p3); rw [two_pow_W_eq]; omega
          · rw [two_pow_W_eq]; omega
      have h01 : ∀ i, lane (A0 + (A1 <<< (W * p3))) i =
          if i < p3 then lane A0 i
          else if i < 2 * p3 then (lane A0 (i - p3) + lane A2 (i - p3) + 1) / 2
          else 0 := fun i => by
        rw [lane_add_of_bound hb_out1, lane_shiftLeft, hA1]
        by_cases h1 : i < p3
        · rw [if_pos h1, if_neg (by omega), Nat.add_zero]
        · rw [if_neg h1, ih0.1 i (by omega), Nat.zero_add, if_pos (by omega)]
          by_cases h2 : i < 2 * p3
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      have hb_out2 : ∀ i, lane (A0 + (A1 <<< (W * p3))) i + lane (A2 <<< (2 * (W * p3))) i < 2 ^ W := fun i => by
        rw [h01, show 2 * (W * p3) = W * (2 * p3) by ring, lane_shiftLeft]
        by_cases h1 : i < p3
        · simp [h1, show ¬(2 * p3 ≤ i) by omega]; exact lane_lt A0 i
        · by_cases h2 : i < 2 * p3
          · simp [h1, h2, show ¬(2 * p3 ≤ i) by omega]
            have := ih0.2.1 (i - p3); have := ih1.2.1 (i - p3); rw [two_pow_W_eq]; omega
          · simp [h1, h2, show 2 * p3 ≤ i by omega]; exact lane_lt A2 (i - 2 * p3)
      have hOut : ∀ i, lane (A0 + (A1 <<< (W * p3)) + (A2 <<< (2 * (W * p3)))) i =
          if i < p3 then lane A0 i
          else if i < 2 * p3 then (lane A0 (i - p3) + lane A2 (i - p3) + 1) / 2
          else if i < 3 * p3 then lane A2 (i - 2 * p3)
          else 0 := fun i => by
        rw [lane_add_of_bound hb_out2, h01, show 2 * (W * p3) = W * (2 * p3) by ring, lane_shiftLeft]
        by_cases h1 : i < p3
        · simp [h1, show ¬(2 * p3 ≤ i) by omega]
        · by_cases h2 : i < 2 * p3
          · simp [h1, h2, show ¬(2 * p3 ≤ i) by omega]
          · by_cases h3 : i < 3 * p3
            · simp [h1, h2, h3, show 2 * p3 ≤ i by omega]
            · simp [h1, h2, h3, show 2 * p3 ≤ i by omega, ih1.1 (i - 2 * p3) (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [hOut]; simp only [pow3] at hi
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · intro i
        rw [hOut]
        split_ifs
        · exact ih0.2.1 i
        · have := ih0.2.1 (i - p3); have := ih1.2.1 (i - p3); omega
        · exact ih1.2.1 (i - 2 * p3)
        · omega
      · intro i hi
        rw [hOut]; simp only [exactLift3Aux, pow3] at hi ⊢
        have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
        by_cases h1 : i < p3
        · rw [if_pos h1, if_pos h1]
          have h := ih0.2.2 i h1; constructor <;> linarith
        · by_cases h2 : i < 2 * p3
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
            have ha := ih0.2.2 (i - p3) (by omega)
            have hb := ih1.2.2 (i - p3) (by omega)
            have hnb := nat_div2_ceil_bounds (lane A0 (i - p3)) (lane A2 (i - p3))
              (exactLift3Aux n c (i - p3)) (exactLift3Aux n (fun z => c (z + 2 ^ n)) (i - p3))
              (d + (n : ℝ)) ha.1 ha.2 hb.1 hb.2
            rw [hcast]; constructor <;> linarith
          · rw [if_neg h1, if_neg h2, if_pos hi, if_neg h1, if_neg h2, if_pos hi]
            have h := ih1.2.2 (i - 2 * p3) (by omega); constructor <;> linarith

lemma lift3_sound_mono {M : ℕ}
    (hzero : ∀ z ≥ N2, lane M z = 0) (hbound : ∀ z, lane M z ≤ 2 ^ 27) :
    (∀ i ≥ N3, lane (lift3 M) i = 0) ∧
    (∀ i, lane (lift3 M) i ≤ 2 ^ 27) ∧
    (∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → evalML M t ≤ evalP (lift3 M) t) := by
  have h := lift3Aux_sound 10 (le_refl 10) M (fun z => (lane M z : ℝ)) 0 (le_refl 0)
    (by simpa [N2] using hzero) hbound (fun z _ => ⟨le_refl _, by linarith⟩)
  refine ⟨h.1, h.2.1, fun t ht => ?_⟩
  change evalMLReal (fun z => (lane M z : ℝ)) t ≤ evalReal (fun i => (lane (lift3 M) i : ℝ)) t
  rw [← evalReal_exactLift3 (fun z => (lane M z : ℝ)) t]
  exact evalReal_mono ht (fun i hi => (h.2.2 i hi).1)

/-! ## 5. Soundness of `leafLinCheck` and `leafHTCheck` -/

lemma biased2_top4_sound {D : ℕ}
    (htop : (D &&& ALL2_TOP4) == ALL2_BIT28) :
    ∀ z < N2, BIAS ≤ lane D z := by
  have heq : D &&& ALL2_TOP4 = ALL2_BIT28 := by simpa using htop
  intro z hz
  have hlane : lane (D &&& ALL2_TOP4) z = lane ALL2_BIT28 z := congrArg (fun X => lane X z) heq
  rw [lane_land] at hlane
  have hlt1 : 0xF <<< 28 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hlt2 : 1 <<< 28 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have ht4 : lane ALL2_TOP4 z = 0xF <<< 28 := by
    unfold ALL2_TOP4; rw [lane_buildAll2 hlt1 z, if_pos hz]
  have hb28 : lane ALL2_BIT28 z = 1 <<< 28 := by
    unfold ALL2_BIT28; rw [lane_buildAll2 hlt2 z, if_pos hz]
  rw [ht4, hb28] at hlane
  have htb := congrArg (fun n => n.testBit 28) hlane
  rw [Nat.testBit_and] at htb
  have h1 : (0xF <<< 28).testBit 28 = true := by decide
  have h2 : (1 <<< 28).testBit 28 = true := by decide
  rw [h1, h2, Bool.and_true] at htb
  have hge : 2 ^ 28 ≤ lane D z := by
    by_contra hlt; push Not at hlt
    have := Nat.testBit_lt_two_pow hlt; rw [htb] at this; cases this
  simpa [BIAS] using hge

lemma leafLin_sound {Hml Tml uNum : ℕ} {H T : ℝ} {t : Fin 10 → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hH0 : 0 ≤ H) (hT0 : 0 ≤ T)
    (hHbound : ∀ z, lane Hml z ≤ SCALE) (hTbound : ∀ z, lane Tml z ≤ SCALE)
    (hH : (SCALE : ℝ) * H ≤ evalML Hml t)
    (hT : (SCALE : ℝ) * T ≤ evalML Tml t)
    (hchk : leafLinCheck Hml Tml uNum = true) :
    H * T ≤ vLoR * (H + T) := by
  unfold leafLinCheck at hchk
  by_cases hu : uNum > 32
  · simp [hu] at hchk
  · simp only [hu, ↓reduceIte] at hchk
    set Hs := ((Hml + ALL2_511) >>> 9) &&& ALL2_LO23
    set Ts := ((Tml + ALL2_511) >>> 9) &&& ALL2_LO23
    set cH := uNum * uNum
    set cT := (32 - uNum) * (32 - uNum)
    have h511 : ∀ z, lane ALL2_511 z = if z < N2 then 511 else 0 :=
      lane_buildAll2 (by rw [two_pow_W_eq]; decide)
    have hlo23 : ∀ z, lane ALL2_LO23 z = if z < N2 then (1 <<< 23) - 1 else 0 :=
      lane_buildAll2 (by rw [two_pow_W_eq]; decide)
    have hHs : ∀ z, lane Hs z = if z < N2 then (lane Hml z + 511) / 512 else 0 := fun z => by
      have hb : ∀ j, lane Hml j + lane ALL2_511 j < 2 ^ W := fun j => by
        rw [h511]; have := hHbound j; rw [SCALE_eq] at *; split_ifs <;> rw [two_pow_W_eq] <;> omega
      change lane (((Hml + ALL2_511) >>> 9) &&& ALL2_LO23) z = _
      rw [lane_land, hlo23]
      by_cases hz : z < N2
      · rw [if_pos hz, if_pos hz]
        have hlo : lane (Hml + ALL2_511) z < 2 ^ (23 + 9) := by
          rw [lane_add_of_bound hb, h511, if_pos hz]; have := hHbound z; rw [SCALE_eq] at *; omega
        rw [lane_shiftRight_masked_gen (by decide) hlo, lane_add_of_bound hb, h511, if_pos hz]; norm_num
      · rw [if_neg hz, if_neg hz, Nat.and_zero]
    have hTs : ∀ z, lane Ts z = if z < N2 then (lane Tml z + 511) / 512 else 0 := fun z => by
      have hb : ∀ j, lane Tml j + lane ALL2_511 j < 2 ^ W := fun j => by
        rw [h511]; have := hTbound j; rw [SCALE_eq] at *; split_ifs <;> rw [two_pow_W_eq] <;> omega
      change lane (((Tml + ALL2_511) >>> 9) &&& ALL2_LO23) z = _
      rw [lane_land, hlo23]
      by_cases hz : z < N2
      · rw [if_pos hz, if_pos hz]
        have hlo : lane (Tml + ALL2_511) z < 2 ^ (23 + 9) := by
          rw [lane_add_of_bound hb, h511, if_pos hz]; have := hTbound z; rw [SCALE_eq] at *; omega
        rw [lane_shiftRight_masked_gen (by decide) hlo, lane_add_of_bound hb, h511, if_pos hz]; norm_num
      · rw [if_neg hz, if_neg hz, Nat.and_zero]
    have hHs_le : ∀ z, lane Hs z ≤ 2 ^ 17 + 1 := fun z => by
      rw [hHs]; split_ifs; have := hHbound z; rw [SCALE_eq] at *; omega; omega
    have hTs_le : ∀ z, lane Ts z ≤ 2 ^ 17 + 1 := fun z => by
      rw [hTs]; split_ifs; have := hTbound z; rw [SCALE_eq] at *; omega; omega
    have hu32 : uNum ≤ 32 := by omega
    have h32u : 32 - uNum ≤ 32 := by omega
    have hcH_le : cH ≤ 1024 := Nat.mul_le_mul hu32 hu32
    have hcT_le : cT ≤ 1024 := Nat.mul_le_mul h32u h32u
    have hmulH : ∀ z, lane (cH * Hs) z = cH * lane Hs z :=
      lane_mul_const cH fun z => by
        have := hHs_le z; rw [two_pow_W_eq]; nlinarith
    have hmulT : ∀ z, lane (cT * Ts) z = cT * lane Ts z :=
      lane_mul_const cT fun z => by
        have := hTs_le z; rw [two_pow_W_eq]; nlinarith
    have hsum_le : ∀ z, cH * lane Hs z + cT * lane Ts z ≤ BIAS + LIN_RHS := fun z => by
      have h1 := hHs_le z; have h2 := hTs_le z
      have hctot : cH + cT ≤ 1024 := by
        dsimp only [cH, cT]
        have hsum32 : uNum + (32 - uNum) = 32 := by omega
        nlinarith
      have : cH * lane Hs z + cT * lane Ts z ≤ (cH + cT) * (2 ^ 17 + 1) := by nlinarith
      have hB : BIAS + LIN_RHS = 2 ^ 28 + 9334696 := rfl
      rw [hB]; nlinarith
    have hsum_ltW : ∀ z, lane (cH * Hs) z + lane (cT * Ts) z < 2 ^ W := fun z => by
      rw [hmulH, hmulT]; have := hsum_le z; have hB : BIAS + LIN_RHS = 2 ^ 28 + 9334696 := rfl
      rw [hB] at this; rw [two_pow_W_eq]; omega
    have hsum_lane : ∀ z, lane (cH * Hs + cT * Ts) z = cH * lane Hs z + cT * lane Ts z := fun z => by
      rw [lane_add_of_bound hsum_ltW, hmulH, hmulT]
    have hBL : ∀ z, lane ALL2_BIAS_LINRHS z = if z < N2 then BIAS + LIN_RHS else 0 :=
      lane_buildAll2 (by unfold BIAS LIN_RHS; rw [two_pow_W_eq]; decide)
    have hD_lane : ∀ z, lane (ALL2_BIAS_LINRHS - (cH * Hs + cT * Ts)) z =
        lane ALL2_BIAS_LINRHS z - lane (cH * Hs + cT * Ts) z :=
      (lane_sub_of_le_aux N2 ALL2_BIAS_LINRHS (cH * Hs + cT * Ts)
        (fun z hz => by rw [hBL, if_neg (by omega)])
        (fun z hz => by rw [hsum_lane, hHs, hTs, if_neg (by omega), if_neg (by omega)]; omega)
        (fun z => by
          rw [hsum_lane, hBL]
          by_cases hz : z < N2
          · rw [if_pos hz]; exact hsum_le z
          · rw [if_neg hz, hHs, hTs, if_neg hz, if_neg hz]; omega)).2
    have hge := biased2_top4_sound hchk
    have hcorner : ∀ z < N2, (cH : ℝ) * (lane Hml z : ℝ) + (cT : ℝ) * (lane Tml z : ℝ) ≤ 512 * (LIN_RHS : ℝ) := by
      intro z hz
      have h1 := hge z hz
      rw [hD_lane, hBL, if_pos hz, hsum_lane] at h1
      have hnat : cH * lane Hs z + cT * lane Ts z ≤ LIN_RHS := by have := hsum_le z; omega
      have hH_ceil : lane Hml z ≤ 512 * lane Hs z := by rw [hHs, if_pos hz]; omega
      have hT_ceil : lane Tml z ≤ 512 * lane Ts z := by rw [hTs, if_pos hz]; omega
      have htot : cH * lane Hml z + cT * lane Tml z ≤ 512 * LIN_RHS := by nlinarith
      exact_mod_cast htot
    have heval : (cH : ℝ) * evalML Hml t + (cT : ℝ) * evalML Tml t ≤ 512 * (LIN_RHS : ℝ) := by
      change (cH : ℝ) * evalMLReal (fun z => (lane Hml z : ℝ)) t +
        (cT : ℝ) * evalMLReal (fun z => (lane Tml z : ℝ)) t ≤ 512 * (LIN_RHS : ℝ)
      rw [← evalMLReal_scale, ← evalMLReal_scale, ← evalMLReal_add, ← evalMLReal_const (512 * (LIN_RHS : ℝ)) t]
      exact evalMLReal_mono ht hcorner
    have hu_bound : ((uNum : ℝ) / 32) ^ 2 * H + (1 - (uNum : ℝ) / 32) ^ 2 * T ≤ vLoR := by
      have hcH_r : (cH : ℝ) = (uNum : ℝ) ^ 2 := by dsimp only [cH]; push_cast; ring
      have hcT_r : (cT : ℝ) = (32 - (uNum : ℝ)) ^ 2 := by
        dsimp only [cT]
        have hu32 : uNum ≤ 32 := by omega
        rw [Nat.cast_mul, Nat.cast_sub hu32]; push_cast; ring
      have hlin_val : (512 * (LIN_RHS : ℝ)) / (1024 * (SCALE : ℝ)) = vLoR := by
        unfold LIN_RHS vLoR; rw [SCALE_eq]; norm_num
      have h1 : (cH : ℝ) * ((SCALE : ℝ) * H) + (cT : ℝ) * ((SCALE : ℝ) * T) ≤ 512 * (LIN_RHS : ℝ) := by
        have hcH0 : (0 : ℝ) ≤ (cH : ℝ) := Nat.cast_nonneg _
        have hcT0 : (0 : ℝ) ≤ (cT : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hSpos : (0 : ℝ) < 1024 * (SCALE : ℝ) := by rw [SCALE_eq]; norm_num
      rw [← hlin_val, le_div_iff₀ hSpos]
      rw [hcH_r, hcT_r] at h1
      linarith
    exact lin_bound_sound hH0 hT0 hu_bound

lemma leafHT_sound {P Hml Tml : ℕ} {m : Fin 6} {swap : Bool} {sosMask : ℕ}
    {H T : ℝ} {t : Fin 10 → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
    (hH0 : 0 ≤ H) (hT0 : 0 ≤ T)
    (hPzero : ∀ i ≥ N3, lane P i = 0) (hPbound : ∀ i, lane P i ≤ SCALE)
    (hHbound : ∀ z, lane Hml z ≤ SCALE) (hTbound : ∀ z, lane Tml z ≤ SCALE)
    (hHT : (SCALE : ℝ) * (H * T) ≤ evalP P t)
    (hH : (SCALE : ℝ) * H ≤ evalML Hml t)
    (hT : (SCALE : ℝ) * T ≤ evalML Tml t)
    (hchk : leafHTCheck P Hml Tml m swap sosMask = true) :
    H * T ≤ vLoR * (H + T) := by
  unfold leafHTCheck at hchk
  set bNum := htModeBNum m
  set rhs := htModeRhs m
  have hrhs_le : rhs ≤ 5231733 := by fin_cases m <;> decide
  have hbNum_le : bNum ≤ 144 := by fin_cases m <;> decide
  have hBR : ∀ i, lane (getBiasHT m) i = if i < N3 then BIAS + rhs else 0 := fun i => by
    rw [getBiasHT_eq]; exact lane_buildAll (by unfold BIAS; rw [two_pow_W_eq]; omega) i
  by_cases hb0 : bNum = 0
  · have hbb : (bNum == 0) = true := beq_iff_eq.mpr hb0
    simp only [hbb, ↓reduceIte] at hchk
    have hD_lane : ∀ i, lane (getBiasHT m - P) i = if i < N3 then BIAS + rhs - lane P i else 0 := by
      have hsub := (lane_sub_of_le_aux N3 (getBiasHT m) P
        (fun i hi => by rw [hBR, if_neg (by omega)])
        hPzero
        (fun i => by
          rw [hBR]
          by_cases hi : i < N3
          · rw [if_pos hi]; have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
          · rw [if_neg hi, hPzero i (by omega)])).2
      intro i; rw [hsub i, hBR]
      by_cases hi : i < N3
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, hPzero i (by omega)]
    have hD_zero : ∀ i ≥ N3, lane (getBiasHT m - P) i = 0 := fun i hi => by rw [hD_lane, if_neg (by omega)]
    have hD_lt : ∀ i, lane (getBiasHT m - P) i < 2 ^ 29 := fun i => by
      rw [hD_lane]; split_ifs
      · unfold BIAS; omega
      · omega
    have hsos := sosApply20_sound sosMask hD_zero hD_lt
    have hnn := evalD_nonneg_of_top4 hchk ht
    have hD_nn : 0 ≤ evalD (getBiasHT m - P) t := le_trans hnn (hsos.2.2 t ht)
    have hD_eq : evalD (getBiasHT m - P) t = (rhs : ℝ) - evalP P t := by
      unfold evalD evalP
      have hsub_r : ∀ i ∈ Finset.range N3,
          ((lane (getBiasHT m - P) i : ℝ) - (BIAS : ℝ)) * B10 i t =
          (rhs : ℝ) * B10 i t - (lane P i : ℝ) * B10 i t := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        rw [hD_lane, if_pos hi']
        have hle : lane P i ≤ BIAS + rhs := by have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
        rw [Nat.cast_sub hle, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hsub_r, Finset.sum_sub_distrib, ← Finset.mul_sum, B10_sum, mul_one]
    have hmain : H * T + ((bNum : ℝ) / 256) * (if swap then T else H) ≤ (rhs : ℝ) / (2 ^ 26 : ℝ) := by
      rw [hb0, Nat.cast_zero, zero_div, zero_mul, add_zero]
      have hSpos : (0 : ℝ) < (2 ^ 26 : ℝ) := by positivity
      rw [le_div_iff₀ hSpos]
      have hS : (SCALE : ℝ) = (2 ^ 26 : ℝ) := by rw [SCALE_eq]; norm_num
      rw [← hS]; linarith
    exact htMode_sound m swap hH0 hT0 hmain
  · have hbb : (bNum == 0) = false := beq_false_of_ne hb0
    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hchk
    set src := if swap then Tml else Hml
    have hsrc_bound : ∀ z, lane src z ≤ SCALE := by cases swap <;> assumption
    have hsrc_eval : (SCALE : ℝ) * (if swap then T else H) ≤ evalML src t := by
      cases swap <;> simpa [src]
    set Qs := ((src + ALL2_255) >>> 8) &&& ALL2_LO24
    set Mq := bNum * Qs
    set M3 := lift3 Mq
    have h255 : ∀ z, lane ALL2_255 z = if z < N2 then 255 else 0 :=
      lane_buildAll2 (by rw [two_pow_W_eq]; decide)
    have hlo24 : ∀ z, lane ALL2_LO24 z = if z < N2 then (1 <<< 24) - 1 else 0 :=
      lane_buildAll2 (by rw [two_pow_W_eq]; decide)
    have hQs : ∀ z, lane Qs z = if z < N2 then (lane src z + 255) / 256 else 0 := fun z => by
      have hb : ∀ j, lane src j + lane ALL2_255 j < 2 ^ W := fun j => by
        rw [h255]; have := hsrc_bound j; rw [SCALE_eq] at *; split_ifs <;> rw [two_pow_W_eq] <;> omega
      change lane (((src + ALL2_255) >>> 8) &&& ALL2_LO24) z = _
      rw [lane_land, hlo24]
      by_cases hz : z < N2
      · rw [if_pos hz, if_pos hz]
        have hlo : lane (src + ALL2_255) z < 2 ^ (24 + 8) := by
          rw [lane_add_of_bound hb, h255, if_pos hz]; have := hsrc_bound z; rw [SCALE_eq] at *; omega
        rw [lane_shiftRight_masked_gen (by decide) hlo, lane_add_of_bound hb, h255, if_pos hz]; norm_num
      · rw [if_neg hz, if_neg hz, Nat.and_zero]
    have hQs_le : ∀ z, lane Qs z ≤ 2 ^ 18 + 1 := fun z => by
      rw [hQs]; split_ifs; have := hsrc_bound z; rw [SCALE_eq] at *; omega; omega
    have hMq : ∀ z, lane Mq z = bNum * lane Qs z :=
      lane_mul_const bNum fun z => by have := hQs_le z; rw [two_pow_W_eq]; nlinarith
    have hMq_zero : ∀ z ≥ N2, lane Mq z = 0 := fun z hz => by rw [hMq, hQs, if_neg (by omega), Nat.mul_zero]
    have hMq_bound : ∀ z, lane Mq z ≤ 2 ^ 26 := fun z => by
      rw [hMq]; have := hQs_le z; nlinarith
    have hL3 := lift3_sound_mono hMq_zero (fun z => le_trans (hMq_bound z) (by decide))
    have hM3_bound : ∀ i, lane M3 i ≤ 2 ^ 27 := hL3.2.1
    have hPM_ltW : ∀ i, lane P i + lane M3 i < 2 ^ W := fun i => by
      have := hPbound i; have := hM3_bound i; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
    have hPM_lane : ∀ i, lane (P + M3) i = lane P i + lane M3 i := lane_add_of_bound hPM_ltW
    have hD_lane : ∀ i, lane (getBiasHT m - (P + M3)) i =
        if i < N3 then BIAS + rhs - (lane P i + lane M3 i) else 0 := by
      have hsub := (lane_sub_of_le_aux N3 (getBiasHT m) (P + M3)
        (fun i hi => by rw [hBR, if_neg (by omega)])
        (fun i hi => by rw [hPM_lane, hPzero i hi, hL3.1 i hi])
        (fun i => by
          rw [hPM_lane, hBR]
          by_cases hi : i < N3
          · rw [if_pos hi]; have := hPbound i; have := hM3_bound i; rw [SCALE_eq] at *; unfold BIAS; omega
          · rw [if_neg hi, hPzero i (by omega), hL3.1 i (by omega)])).2
      intro i; rw [hsub i, hBR, hPM_lane]
      by_cases hi : i < N3
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, hPzero i (by omega), hL3.1 i (by omega)]
    have hD_zero : ∀ i ≥ N3, lane (getBiasHT m - (P + M3)) i = 0 := fun i hi => by
      rw [hD_lane, if_neg (by omega)]
    have hD_lt : ∀ i, lane (getBiasHT m - (P + M3)) i < 2 ^ 29 := fun i => by
      rw [hD_lane]; split_ifs
      · unfold BIAS; omega
      · omega
    have hsos := sosApply20_sound sosMask hD_zero hD_lt
    have hnn := evalD_nonneg_of_top4 hchk ht
    have hD_nn : 0 ≤ evalD (getBiasHT m - (P + M3)) t := le_trans hnn (hsos.2.2 t ht)
    have hD_eq : evalD (getBiasHT m - (P + M3)) t = (rhs : ℝ) - evalP P t - evalP M3 t := by
      unfold evalD evalP
      have hsub_r : ∀ i ∈ Finset.range N3,
          ((lane (getBiasHT m - (P + M3)) i : ℝ) - (BIAS : ℝ)) * B10 i t =
          (rhs : ℝ) * B10 i t - (lane P i : ℝ) * B10 i t - (lane M3 i : ℝ) * B10 i t := fun i hi => by
        have hi' := Finset.mem_range.mp hi
        rw [hD_lane, if_pos hi']
        have hle : lane P i + lane M3 i ≤ BIAS + rhs := by
          have := hPbound i; have := hM3_bound i; rw [SCALE_eq] at *; unfold BIAS; omega
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hsub_r, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, B10_sum, mul_one]
    have hMq_ge : ((bNum : ℝ) / 256) * evalML src t ≤ evalML Mq t := by
      change ((bNum : ℝ) / 256) * evalMLReal (fun z => (lane src z : ℝ)) t ≤
        evalMLReal (fun z => (lane Mq z : ℝ)) t
      rw [← evalMLReal_scale]
      apply evalMLReal_mono ht
      intro z hz
      rw [hMq, hQs, if_pos hz]
      have hceil : lane src z ≤ 256 * ((lane src z + 255) / 256) := by omega
      have hceil_r : (lane src z : ℝ) ≤ 256 * (((lane src z + 255) / 256 : ℕ) : ℝ) := by exact_mod_cast hceil
      have hb0' : (0 : ℝ) ≤ (bNum : ℝ) := by positivity
      rw [Nat.cast_mul]; nlinarith
    have hM3_ge : ((bNum : ℝ) / 256) * ((SCALE : ℝ) * (if swap then T else H)) ≤ evalP M3 t := by
      have hb0' : (0 : ℝ) ≤ (bNum : ℝ) / 256 := by positivity
      calc ((bNum : ℝ) / 256) * ((SCALE : ℝ) * (if swap then T else H))
          ≤ ((bNum : ℝ) / 256) * evalML src t := mul_le_mul_of_nonneg_left hsrc_eval hb0'
        _ ≤ evalML Mq t := hMq_ge
        _ ≤ evalP M3 t := hL3.2.2 t ht
    have hmain : H * T + ((bNum : ℝ) / 256) * (if swap then T else H) ≤ (rhs : ℝ) / (2 ^ 26 : ℝ) := by
      have hSpos : (0 : ℝ) < (2 ^ 26 : ℝ) := by positivity
      rw [le_div_iff₀ hSpos]
      have hS : (SCALE : ℝ) = (2 ^ 26 : ℝ) := by rw [SCALE_eq]; norm_num
      rw [← hS]; linarith
    exact htMode_sound m swap hH0 hT0 hmain

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARML
