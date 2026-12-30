import SevenExceptions

/-!
# Pure-Kernel 6D Kronecker Base-3 SWAR Product Bound for `q19258`

Eliminates `q19258` on the sorted bias cone
`q 1 ≤ q 0`, `q 2 ≤ q 1`, `q 8 ≤ q 2`, `q 7 ≤ q 2`, `q 6 ≤ q 1`
by factoring `H(x, y) = x₀ x₁ x₂ · H₄(y)` and `T(x, y) = ∑_{s=0}^7 f_s(x) · T_s(y)`
into 6 variables `y = (q₃, ..., q₈)` and checking 210 dyadic boxes via 6D Kronecker
base-3 SWAR (`729 = 3^6` lanes, `W = 144` bits per lane). Pure kernel `rfl`, zero
`native_decide`, zero custom axioms.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks.Q19258SWAR

open OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob prob_nonneg)

set_option exponentiation.threshold 2000

/-! ## 1. Executable 6D Kronecker Base-3 SWAR Checker -/

def W : ℕ := 144

def pow3 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 27
  | 4 => 81
  | _ => 243

def kron6 (step : ℕ → ℕ → ℕ) (init : ℕ) : ℕ :=
  let a0 := step 0 init
  let a1 := step 1 a0
  let a2 := step 2 a1
  let a3 := step 3 a2
  let a4 := step 4 a3
  step 5 a4

def b3_0 : ℕ := 2 ^ W
def b3_1 : ℕ := b3_0 * b3_0 * b3_0
def b3_2 : ℕ := b3_1 * b3_1 * b3_1
def b3_3 : ℕ := b3_2 * b3_2 * b3_2
def b3_4 : ℕ := b3_3 * b3_3 * b3_3
def b3_5 : ℕ := b3_4 * b3_4 * b3_4

def powB3 : ℕ → ℕ
  | 0 => b3_0
  | 1 => b3_1
  | 2 => b3_2
  | 3 => b3_3
  | 4 => b3_4
  | _ => b3_5

def top729 : ℕ :=
  kron6 (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) (2 ^ (W - 1))

def cweights729 : ℕ :=
  kron6 (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) 1

def laneMask3 (k : ℕ) : ℕ :=
  kron6 (fun e acc => if e == k then acc else acc + acc * powB3 e) (2 ^ W - 1)

def mask0 : ℕ := laneMask3 0
def mask1 : ℕ := laneMask3 1
def mask2 : ℕ := laneMask3 2
def mask3 : ℕ := laneMask3 3
def mask4 : ℕ := laneMask3 4
def mask5 : ℕ := laneMask3 5

def getMask : ℕ → ℕ
  | 0 => mask0
  | 1 => mask1
  | 2 => mask2
  | 3 => mask3
  | 4 => mask4
  | _ => mask5

def restrict1 (k l r : ℕ) (h : ℕ) : ℕ :=
  let m := getMask k
  let sh := powB3 k
  let a := h &&& m
  let b := (h / sh) &&& m
  ((64 - l) * a + l * b) + ((64 - r) * a + r * b) * sh

def restrict6 (l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8 h : ℕ) : ℕ :=
  let h := restrict1 0 l3 r3 h
  let h := restrict1 1 l4 r4 h
  let h := restrict1 2 l5 r5 h
  let h := restrict1 3 l6 r6 h
  let h := restrict1 4 l7 r7 h
  restrict1 5 l8 r8 h

def packAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, m, idx, _ => if (m / 2 ^ idx) % 2 == 1 then 1 else 0
  | n + 1, m, idx, stride =>
    let lo := packAux n m idx (stride + stride)
    let hi := packAux n m (idx + stride) (stride + stride)
    lo + hi * powB3 (5 - n)

def packMask6 (m : ℕ) : ℕ := packAux 6 m 0 1

def H4Bits : ℕ := 16755818338713600000
def TSBits : Fin 8 → ℕ
  | 0 => 12885233943
  | 1 => 50463232
  | 2 => 5514738009088
  | 3 => 2199090364416
  | 4 => 4785143324606464
  | 5 => 562950221856768
  | 6 => 1143492092887040
  | 7 => 1657324662872342528

def H4P : ℕ := packMask6 H4Bits
def TS0P : ℕ := packMask6 (TSBits 0)
def TS1P : ℕ := packMask6 (TSBits 1)
def TS2P : ℕ := packMask6 (TSBits 2)
def TS3P : ℕ := packMask6 (TSBits 3)
def TS4P : ℕ := packMask6 (TSBits 4)
def TS5P : ℕ := packMask6 (TSBits 5)
def TS6P : ℕ := packMask6 (TSBits 6)
def TS7P : ℕ := packMask6 (TSBits 7)

def rhsConst : ℕ := 967 * 64 * (64 ^ 18)
def rhsAll : ℕ := rhsConst * cweights729
def rhsPlusTop : ℕ := rhsAll + top729

def qmaxN (l r M : ℕ) : ℕ :=
  if 2 * r ≤ M then 4 * r * (M - r)
  else if 2 * l ≥ M then 4 * l * (M - l)
  else M * M

def checkLeaf (l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ) : Bool :=
  let q0 := qmaxN l0 r0 64
  let q1 := qmaxN l1 r1 64
  let q2 := qmaxN l2 r2 64
  let c0 := 16 * qmaxN (l0 * l1 * l2) (r0 * r1 * r2) 262144
  let e0 := 256 * r0
  let e1 := 256 * r1
  let e2 := 256 * r2
  let c1 := q0 * e1 * e2
  let c2 := e0 * q1 * e2
  let c3 := q0 * q1 * e2
  let c4 := e0 * e1 * q2
  let c5 := q0 * e1 * q2
  let c6 := e0 * q1 * q2
  let c7 := q0 * q1 * q2
  let Hb := restrict6 l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8 H4P
  let T0 := c0 * TS0P + c1 * TS1P + c2 * TS2P + c3 * TS3P +
            c4 * TS4P + c5 * TS5P + c6 * TS6P + c7 * TS7P
  let Tb := restrict6 l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8 T0
  ((rhsPlusTop - 50000 * (Hb * Tb)) &&& top729) == top729

inductive BTree where
  | leaf
  | prune
  | split (i mid : ℕ) (lo hi : BTree)

def tightenStep (l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ) :=
  let l2' := max l2 (max l7 l8)
  let l1' := max l1 (max l2' l6)
  let l0' := max l0 l1'
  let r1' := min r1 r0
  let r2' := min r2 r1'
  let r6' := min r6 r1'
  let r7' := min r7 r2'
  let r8' := min r8 r2'
  (l0', l1', l2', l3, l4, l5, l6, l7, l8, r0, r1', r2', r3, r4, r5, r6', r7', r8')

def checkTree : BTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | t, l0, l1, l2, l3, l4, l5, l6, l7, l8, r0, r1, r2, r3, r4, r5, r6, r7, r8 =>
    let (l0, l1, l2, l3, l4, l5, l6, l7, l8, r0, r1, r2, r3, r4, r5, r6, r7, r8) :=
      tightenStep l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
    if l0 > r0 || l1 > r1 || l2 > r2 || l3 > r3 || l4 > r4 || l5 > r5 || l6 > r6 || l7 > r7 || l8 > r8 then
      true
    else match t with
      | .prune => false
      | .leaf => checkLeaf l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
      | .split i mid lo hi =>
        decide (mid ≤ 64) &&
        match i with
        | 0 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 mid r1 r2 r3 r4 r5 r6 r7 r8 &&
               checkTree hi mid l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 1 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 mid r2 r3 r4 r5 r6 r7 r8 &&
               checkTree hi l0 mid l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 2 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 mid r3 r4 r5 r6 r7 r8 &&
               checkTree hi l0 l1 mid l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 3 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 mid r4 r5 r6 r7 r8 &&
               checkTree hi l0 l1 l2 mid l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 4 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 mid r5 r6 r7 r8 &&
               checkTree hi l0 l1 l2 l3 mid l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 5 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 mid r6 r7 r8 &&
               checkTree hi l0 l1 l2 l3 l4 mid l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 6 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 mid r7 r8 &&
               checkTree hi l0 l1 l2 l3 l4 l5 mid l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | 7 => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 mid r8 &&
               checkTree hi l0 l1 l2 l3 l4 l5 l6 mid l8 r0 r1 r2 r3 r4 r5 r6 r7 r8
        | _ => checkTree lo l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 mid &&
               checkTree hi l0 l1 l2 l3 l4 l5 l6 l7 mid r0 r1 r2 r3 r4 r5 r6 r7 r8

def certTree : BTree := (.split 0 32 .leaf (.split 1 32 .leaf (.split 1 48 (.split 3 32 (.split 4 32 (.split 5 32 .leaf (.split 5 48 .leaf (.split 6 24 .leaf (.split 1 40 .leaf (.split 0 52 .leaf .leaf))))) (.split 5 32 (.split 4 48 .leaf (.split 1 40 .leaf .leaf)) (.split 1 40 .leaf (.split 4 48 (.split 5 48 .leaf .leaf) (.split 5 48 .leaf .leaf))))) (.split 2 24 .leaf (.split 4 32 (.split 5 32 (.split 3 48 .leaf .leaf) (.split 1 40 .leaf (.split 2 36 .leaf (.split 8 24 .leaf (.split 3 48 (.split 5 48 (.split 2 42 .leaf (.split 0 53 .leaf .leaf)) (.split 2 42 .leaf (.split 0 53 .leaf .leaf))) (.split 5 48 (.split 0 52 .leaf .leaf) .leaf)))))) (.split 5 32 (.split 1 40 .leaf (.split 2 36 .leaf (.split 8 24 .leaf (.split 3 48 (.split 4 48 (.split 2 42 .leaf (.split 0 53 .leaf .leaf)) (.split 2 42 .leaf (.split 0 53 .leaf .leaf))) (.split 4 48 (.split 0 52 .leaf .leaf) .leaf))))) .leaf)))) (.split 3 32 (.split 4 32 (.split 6 32 (.split 0 56 .leaf (.split 2 32 .leaf (.split 2 48 (.split 3 16 .leaf .leaf) (.split 2 56 .leaf .leaf)))) (.split 1 56 (.split 5 32 .leaf (.split 2 28 .leaf (.split 2 42 .leaf (.split 7 28 (.split 8 28 .leaf (.split 1 52 (.split 5 48 .leaf .leaf) (.split 2 49 .leaf .leaf))) (.split 1 52 .leaf (.split 5 48 .leaf .leaf)))))) (.split 2 32 .leaf (.split 5 32 .leaf (.split 7 32 (.split 8 32 .leaf (.split 8 48 (.split 6 48 .leaf .leaf) .leaf)) (.split 2 48 (.split 2 40 .leaf .leaf) (.split 5 48 .leaf .leaf))))))) (.split 5 32 (.split 2 32 .leaf (.split 1 56 (.split 2 44 .leaf (.split 7 28 .leaf (.split 6 28 (.split 8 28 .leaf (.split 2 50 (.split 4 48 .leaf .leaf) (.split 4 48 .leaf .leaf))) (.split 2 50 .leaf (.split 4 48 .leaf .leaf))))) (.split 6 32 (.split 8 32 .leaf (.split 2 48 .leaf (.split 1 60 (.split 4 48 .leaf .leaf) .leaf))) (.split 1 60 (.split 4 48 .leaf .leaf) .leaf)))) (.split 6 32 (.split 2 32 .leaf (.split 2 48 (.split 4 48 .leaf .leaf) (.split 1 56 (.split 4 48 .leaf .leaf) (.split 4 48 .leaf .leaf)))) (.split 7 32 (.split 1 56 (.split 4 48 .leaf .leaf) .leaf) (.split 1 56 (.split 4 48 (.split 5 48 (.split 1 52 .leaf (.split 2 44 .leaf .leaf)) (.split 7 44 (.split 2 44 .leaf .leaf) (.split 0 56 .leaf .leaf))) (.split 5 48 (.split 1 52 .leaf (.split 2 44 .leaf .leaf)) (.split 2 44 .leaf .leaf))) (.split 2 48 (.split 4 48 (.split 6 48 .leaf .leaf) (.split 5 48 .leaf .leaf)) (.split 1 60 (.split 4 48 (.split 5 48 .leaf .leaf) .leaf) (.split 4 48 .leaf .leaf)))))))) (.split 1 56 (.split 4 32 (.split 5 32 (.split 2 28 .leaf (.split 2 42 .leaf (.split 6 28 (.split 7 28 .leaf (.split 2 49 (.split 3 48 .leaf .leaf) (.split 2 52 .leaf .leaf))) (.split 1 52 .leaf (.split 3 48 .leaf .leaf))))) (.split 8 28 .leaf (.split 6 28 (.split 3 48 .leaf .leaf) (.split 1 52 (.split 3 48 (.split 5 48 (.split 0 56 .leaf .leaf) (.split 8 40 .leaf (.split 0 56 .leaf .leaf))) (.split 5 48 (.split 2 40 .leaf .leaf) .leaf)) (.split 3 48 (.split 2 42 .leaf (.split 5 48 (.split 2 49 .leaf .leaf) (.split 2 49 .leaf (.split 8 42 .leaf .leaf)))) (.split 5 48 (.split 6 42 .leaf .leaf) .leaf)))))) (.split 2 28 .leaf (.split 5 32 (.split 7 28 (.split 3 48 .leaf .leaf) (.split 2 42 (.split 3 48 .leaf .leaf) (.split 8 28 .leaf (.split 6 28 (.split 2 49 (.split 3 48 (.split 4 48 (.split 0 56 .leaf .leaf) .leaf) (.split 4 48 .leaf .leaf)) (.split 3 48 (.split 4 48 (.split 1 52 .leaf .leaf) (.split 8 42 .leaf .leaf)) (.split 4 48 (.split 7 42 .leaf .leaf) .leaf))) .leaf)))) (.split 6 28 .leaf .leaf)))) (.split 4 32 (.split 6 32 (.split 2 32 .leaf (.split 5 32 (.split 7 32 .leaf (.split 2 48 .leaf (.split 1 60 (.split 3 48 .leaf .leaf) .leaf))) (.split 2 48 .leaf (.split 3 48 .leaf .leaf)))) (.split 5 32 (.split 1 60 (.split 3 48 .leaf .leaf) .leaf) (.split 8 32 .leaf (.split 2 48 (.split 3 48 (.split 6 48 .leaf .leaf) (.split 5 48 .leaf .leaf)) (.split 3 48 (.split 1 60 (.split 5 48 .leaf .leaf) .leaf) (.split 5 48 .leaf .leaf)))))) (.split 2 32 .leaf (.split 5 32 (.split 7 32 (.split 2 48 .leaf .leaf) (.split 8 32 (.split 2 48 .leaf .leaf) (.split 2 48 (.split 3 48 (.split 4 48 .leaf .leaf) .leaf) (.split 2 56 (.split 3 48 (.split 4 48 .leaf .leaf) .leaf) (.split 3 48 .leaf .leaf))))) (.split 6 32 (.split 2 48 .leaf .leaf) .leaf)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem certTree_ok : checkTree certTree 0 0 0 0 0 0 0 0 0 64 64 64 64 64 64 64 64 64 = true := rfl

/-! ## 2. Base-`2^W` Lane Packing Soundness (6D, `729 = 3^6` lanes) -/

section Theory

private abbrev B : ℕ := 2 ^ W
private abbrev Tguard : ℕ := 2 ^ (W - 1)

private def packVec (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * B ^ i

private lemma pow_W_eq : B = 2 * Tguard := by decide

private lemma packVec_lt {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f < B ^ N := by
  induction N with
  | zero => simp [packVec]
  | succ n ih =>
    unfold packVec at ih ⊢
    rw [Finset.sum_range_succ]
    have hlt := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hn := hf n (Nat.lt_succ_self n)
    have h1 : ∑ x ∈ Finset.range n, f x * B ^ x + f n * B ^ n < B ^ n + f n * B ^ n :=
      Nat.add_lt_add_right hlt _
    have h2 : B ^ n + f n * B ^ n = (f n + 1) * B ^ n := by ring
    have h3 : (f n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ hn
    have h4 : B * B ^ n = B ^ (n + 1) := by rw [pow_succ, mul_comm]
    omega

private lemma packVec_split (N k : ℕ) (hk : k ≤ N) (f : ℕ → ℕ) :
    packVec N f = packVec k f + (∑ j ∈ Finset.range (N - k), f (k + j) * B ^ j) * B ^ k := by
  unfold packVec
  have hN : N = k + (N - k) := (Nat.add_sub_of_le hk).symm
  conv_lhs => rw [hN, Finset.sum_range_add]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]; ring

private lemma packVec_div_pow {N k : ℕ} (hk : k ≤ N) {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f / B ^ k = ∑ j ∈ Finset.range (N - k), f (k + j) * B ^ j := by
  rw [packVec_split N k hk f]
  have hpos : 0 < B ^ k := by positivity
  have hlt : packVec k f < B ^ k := packVec_lt fun i hi => hf i (lt_of_lt_of_le hi hk)
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

private lemma packVec_coeff {N k : ℕ} (hk : k < N) {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    (packVec N f / B ^ k) % B = f k := by
  rw [packVec_div_pow hk.le hf]
  have hsub : N - k = 1 + (N - (k + 1)) := by omega
  rw [hsub, Finset.sum_range_add]
  simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero, mul_one]
  have hshift : ∑ x ∈ Finset.range (N - (k + 1)), f (k + (1 + x)) * B ^ (1 + x) =
      (∑ x ∈ Finset.range (N - (k + 1)), f (k + 1 + x) * B ^ x) * B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [show k + (1 + x) = k + 1 + x by omega, pow_add, pow_one]; ring
  rw [hshift, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]

private lemma testBit_packVec {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) (r : ℕ) :
    (packVec N f).testBit r = if r / W < N then (f (r / W)).testBit (r % W) else false := by
  have hW : 0 < W := by decide
  have hr : r = (r / W) * W + r % W := (Nat.div_add_mod' r W).symm
  have hmod : r % W < W := Nat.mod_lt r hW
  conv_lhs => rw [Nat.testBit, hr, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
  have hBpow : 2 ^ ((r / W) * W) = B ^ (r / W) := by rw [mul_comm, pow_mul]
  rw [hBpow]
  split_ifs with hlt
  · have hmodB : ((packVec N f / B ^ (r / W)) / 2 ^ (r % W)) % 2 =
        (((packVec N f / B ^ (r / W)) % B) / 2 ^ (r % W)) % 2 := by
      have hdiv : 2 ^ (r % W + 1) ∣ B := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (packVec N f / B ^ (r / W)) =
          ((packVec N f / B ^ (r / W)) % B) + B * ((packVec N f / B ^ (r / W)) / B) :=
        (Nat.mod_add_div _ _).symm
      obtain ⟨q, hq⟩ := hdiv
      have hB : B = (2 * q) * 2 ^ (r % W) := by rw [hq, pow_succ]; ring
      have h2 : (packVec N f / B ^ (r / W)) / 2 ^ (r % W) =
          (packVec N f / B ^ (r / W) % B) / 2 ^ (r % W) + 2 * (q * (packVec N f / B ^ (r / W) / B)) := by
        conv_lhs => rw [h1]
        rw [show B * (packVec N f / B ^ (r / W) / B) =
            (2 * (q * (packVec N f / B ^ (r / W) / B))) * 2 ^ (r % W) by rw [hB]; ring,
            Nat.add_mul_div_right _ _ (by positivity)]
      rw [h2, Nat.add_mul_mod_self_left]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.and_one_is_mod]
    simp only [Nat.mod_two_bne_zero]
    rw [hmodB, packVec_coeff hlt hf]
  · have hge : N ≤ r / W := Nat.le_of_not_lt hlt
    have hlt1 : packVec N f < B ^ (r / W) :=
      lt_of_lt_of_le (packVec_lt hf) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.div_eq_of_lt hlt1, Nat.zero_div]; rfl

private lemma packVec_add {N : ℕ} (f g : ℕ → ℕ) :
    packVec N f + packVec N g = packVec N (fun i => f i + g i) := by
  unfold packVec; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma packVec_mul_left {N : ℕ} (c : ℕ) (f : ℕ → ℕ) :
    c * packVec N f = packVec N (fun i => c * f i) := by
  unfold packVec; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

private lemma packVec_land_mask {N : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) (P : ℕ → Bool) :
    packVec N f &&& packVec N (fun i => if P i then B - 1 else 0) =
    packVec N (fun i => if P i then f i else 0) := by
  have hm : ∀ i < N, (if P i then B - 1 else 0) < B := fun i _ => by cases P i <;> decide
  have hres : ∀ i < N, (if P i then f i else 0) < B := fun i hi => by
    split_ifs; exact hf i hi; decide
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_and, testBit_packVec hf, testBit_packVec hm, testBit_packVec hres]
  by_cases hlt : r / W < N
  · rw [if_pos hlt, if_pos hlt, if_pos hlt]
    cases hP : P (r / W)
    · simp [Nat.zero_testBit]
    · simp only [↓reduceIte]
      have hmaskBit : (B - 1).testBit (r % W) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (Nat.mod_lt r (by decide))
      rw [hmaskBit, Bool.and_true]
  · simp [hlt]

private lemma packVec_shiftRight {N s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f >>> (s * W) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  have hres : ∀ i < N, (if i + s < N then f (i + s) else 0) < B := fun i _ => by
    split_ifs with h; exact hf _ h; decide
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_shiftRight, testBit_packVec hf, testBit_packVec hres]
  have hW : 0 < W := by decide
  have hdiv : (s * W + r) / W = r / W + s := by rw [add_comm, Nat.add_mul_div_right _ _ hW]
  have hmod : (s * W + r) % W = r % W := by rw [add_comm, Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  by_cases h1 : r / W + s < N <;> by_cases h2 : r / W < N
  · simp [h1, h2]
  · omega
  · simp [h1, h2, Nat.zero_testBit]
  · simp [h1, h2]

private lemma packVec_div_pow_shift {N s : ℕ} {f : ℕ → ℕ} (hf : ∀ i < N, f i < B) :
    packVec N f / 2 ^ (s * W) = packVec N (fun i => if i + s < N then f (i + s) else 0) := by
  rw [← Nat.shiftRight_eq_div_pow]; exact packVec_shiftRight hf

private lemma packVec_congr {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    packVec N f = packVec N g := by
  unfold packVec; apply Finset.sum_congr rfl; intro i hi; rw [h i (Finset.mem_range.mp hi)]

private def digit3 (w e : ℕ) : ℕ := (w / 3 ^ e) % 3
private def ones3 (w : ℕ) : ℕ := ∑ e : Fin 6, if digit3 w e.val = 1 then 1 else 0

private lemma pow3_eq_three_pow (e : Fin 6) : pow3 e.val = 3 ^ e.val := by fin_cases e <;> rfl

private lemma powB3_eq (e : Fin 6) : powB3 e.val = 2 ^ (pow3 e.val * W) := by
  have hmul3 (k : ℕ) : k * W + k * W + k * W = (3 * k) * W := by ring
  have h0 : b3_0 = 2 ^ (1 * W) := by simp [b3_0, W]
  have h1 : b3_1 = 2 ^ (3 * W) := by rw [b3_1, h0, ← pow_add, ← pow_add, hmul3]
  have h2 : b3_2 = 2 ^ (9 * W) := by rw [b3_2, h1, ← pow_add, ← pow_add, hmul3]
  have h3 : b3_3 = 2 ^ (27 * W) := by rw [b3_3, h2, ← pow_add, ← pow_add, hmul3]
  have h4 : b3_4 = 2 ^ (81 * W) := by rw [b3_4, h3, ← pow_add, ← pow_add, hmul3]
  have h5 : b3_5 = 2 ^ (243 * W) := by rw [b3_5, h4, ← pow_add, ← pow_add, hmul3]
  fin_cases e <;> simp [powB3, pow3, h0, h1, h2, h3, h4, h5]

private lemma powB3_sq (e : Fin 6) : powB3 e.val * powB3 e.val = 2 ^ (2 * pow3 e.val * W) := by
  rw [powB3_eq e, ← pow_add]; congr 1; ring

private lemma kron6_packVec (init : ℕ) (g : ℕ → ℕ → ℕ) :
    kron6 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) init =
    packVec 729 (fun w => init * ∏ e : Fin 6, g e.val (digit3 w e.val)) := by
  let F (k w : ℕ) : ℕ := init * ∏ e ∈ Finset.range k, g e (digit3 w e)
  have hF_step (k : ℕ) (hk : k < 6) (acc : ℕ) (hacc : acc = packVec (3 ^ k) (F k)) :
      g k 0 * acc + (g k 1 * acc) * powB3 k + (g k 2 * acc) * (powB3 k * powB3 k) =
      packVec (3 ^ (k + 1)) (F (k + 1)) := by
    have hp3 : pow3 k = 3 ^ k := pow3_eq_three_pow ⟨k, hk⟩
    rw [powB3_sq ⟨k, hk⟩, powB3_eq ⟨k, hk⟩, hacc, hp3]
    have hsh (c d : ℕ) :
        (c * packVec (3 ^ k) (F k)) * 2 ^ (d * 3 ^ k * W) =
        ∑ r ∈ Finset.range (3 ^ k), (c * F k r) * B ^ (r + d * 3 ^ k) := by
      rw [packVec_mul_left]; unfold packVec; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      rw [show 2 ^ (d * 3 ^ k * W) = B ^ (d * 3 ^ k) by rw [mul_comm, pow_mul], mul_assoc, ← pow_add]
    have hblock (d : ℕ) (hd : d < 3) :
        (g k d * packVec (3 ^ k) (F k)) * 2 ^ (d * 3 ^ k * W) =
        ∑ r ∈ Finset.range (3 ^ k), F (k + 1) (d * 3 ^ k + r) * B ^ (d * 3 ^ k + r) := by
      rw [hsh]
      apply Finset.sum_congr rfl; intro r hr
      have hrlt : r < 3 ^ k := Finset.mem_range.mp hr
      rw [add_comm r (d * 3 ^ k)]
      congr 1
      dsimp only [F]; rw [Finset.prod_range_succ]
      have hdk : digit3 (d * 3 ^ k + r) k = d := by
        unfold digit3
        rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrlt,
            zero_add, Nat.mod_eq_of_lt hd]
      have hprev : ∏ e ∈ Finset.range k, g e (digit3 (d * 3 ^ k + r) e) =
          ∏ e ∈ Finset.range k, g e (digit3 r e) := by
        apply Finset.prod_congr rfl; intro e he
        have helt : e < k := Finset.mem_range.mp he
        congr 1; unfold digit3
        have hpow : 3 ^ k = 3 ^ e * 3 ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le helt.le]
        obtain ⟨q, hq⟩ := dvd_pow_self 3 (show k - e ≠ 0 by omega)
        rw [hpow, show d * (3 ^ e * 3 ^ (k - e)) + r = r + (d * (3 * q)) * 3 ^ e by rw [hq]; ring,
            Nat.add_mul_div_right _ _ (by positivity), show d * (3 * q) = 3 * (d * q) by ring,
            Nat.add_mul_mod_self_left]
      rw [hdk, hprev]; ring
    have hb0 := hblock 0 (by decide)
    have hb1 := hblock 1 (by decide)
    have hb2 := hblock 2 (by decide)
    simp only [zero_mul, zero_add, one_mul] at hb0 hb1 ⊢
    rw [show g k 0 * packVec (3 ^ k) (F k) = (g k 0 * packVec (3 ^ k) (F k)) * 2 ^ 0 by simp, hb0, hb1, hb2]
    unfold packVec
    rw [show 3 ^ (k + 1) = 3 ^ k + 3 ^ k + 3 ^ k by rw [pow_succ]; ring,
        Finset.sum_range_add, Finset.sum_range_add, show 3 ^ k + 3 ^ k = 2 * 3 ^ k by ring]
  have hinit : init = packVec (3 ^ 0) (F 0) := by simp [packVec, F]
  have s1 := hF_step 0 (by decide) init hinit
  have s2 := hF_step 1 (by decide) (packVec (3 ^ 1) (F 1)) rfl
  have s3 := hF_step 2 (by decide) (packVec (3 ^ 2) (F 2)) rfl
  have s4 := hF_step 3 (by decide) (packVec (3 ^ 3) (F 3)) rfl
  have s5 := hF_step 4 (by decide) (packVec (3 ^ 4) (F 4)) rfl
  have s6 := hF_step 5 (by decide) (packVec (3 ^ 5) (F 5)) rfl
  unfold kron6; dsimp only
  rw [s1, s2, s3, s4, s5, s6]
  change packVec 729 (F 6) = _
  apply packVec_congr; intro w _
  dsimp only [F]; rw [Fin.prod_univ_eq_prod_range (fun e => g e (digit3 w e))]

private lemma top729_eq : top729 = packVec 729 (fun _ => Tguard) := by
  have h := kron6_packVec Tguard (fun _ _ => 1)
  have hrew : top729 = kron6 (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) Tguard := by
    have hs : (fun e acc => let p := powB3 e; acc + acc * p + acc * (p * p)) =
        (fun e acc => 1 * acc + (1 * acc) * powB3 e + (1 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [one_mul]
    unfold top729; rw [hs]
  rw [hrew, h]; apply packVec_congr; intro w _; simp

private lemma cweights729_eq : cweights729 = packVec 729 (fun w => 2 ^ ones3 w) := by
  let g : ℕ → ℕ → ℕ := fun _ d => if d = 1 then 2 else 1
  have h := kron6_packVec 1 g
  have hrew : cweights729 =
      kron6 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) 1 := by
    have hs : (fun e acc => let p := powB3 e; acc + (acc + acc) * p + acc * (p * p)) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; simp only [g, zero_ne_one, ↓reduceIte, one_mul, two_mul, OfNat.ofNat_ne_one]
    unfold cweights729; rw [hs]
  rw [hrew, h]
  apply packVec_congr; intro w _
  simp only [one_mul, ones3]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro e _
  simp only [g]; split_ifs <;> simp

private lemma allLe729_sound {f g : ℕ → ℕ}
    (hf : ∀ i < 729, f i < Tguard) (hg : ∀ i < 729, g i < Tguard)
    (hchk : (((packVec 729 g + top729) - packVec 729 f) &&& top729) == top729) :
    ∀ i < 729, f i ≤ g i := by
  classical
  have hTltB : Tguard < B := by decide
  have hsum : packVec 729 g + top729 = packVec 729 (fun i => g i + Tguard) := by
    rw [top729_eq, packVec_add]
  have hgtB : ∀ i < 729, g i + Tguard < B := fun i hi => by
    have := hg i hi; rw [pow_W_eq]; omega
  have hftB : ∀ i < 729, f i < B := fun i hi => lt_trans (hf i hi) hTltB
  simp only [beq_iff_eq, hsum] at hchk
  by_contra hnot; push Not at hnot
  let i0 := Nat.find hnot
  have hi0_spec : i0 < 729 ∧ g i0 < f i0 := Nat.find_spec hnot
  have hi0_lt : i0 < 729 := hi0_spec.1
  have hviol : g i0 < f i0 := hi0_spec.2
  have hmin : ∀ j < i0, f j ≤ g j := fun j hj => by
    by_contra hc; push Not at hc
    exact Nat.find_min hnot hj ⟨lt_trans hj hi0_lt, hc⟩
  set P := packVec 729 (fun i => g i + Tguard)
  set Q := packVec 729 f
  have hPQ : Q ≤ P := by
    by_contra hlt; push Not at hlt
    have h0 : P - Q = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [h0, Nat.zero_and] at hchk
    have hpos : 0 < top729 := by
      rw [top729_eq]; unfold packVec
      exact lt_of_lt_of_le (by decide : 0 < Tguard * B ^ 0)
        (Finset.single_le_sum (f := fun i => Tguard * B ^ i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by decide)))
    omega
  set D := P - Q
  have hP1 := packVec_split 729 (i0 + 1) hi0_lt (fun i => g i + Tguard)
  have hQ1 := packVec_split 729 (i0 + 1) hi0_lt f
  have hL_le : packVec i0 f ≤ packVec i0 (fun i => g i + Tguard) := by
    unfold packVec; apply Finset.sum_le_sum; intro j hj
    exact Nat.mul_le_mul_right _ (Nat.le_trans (hmin j (Finset.mem_range.mp hj)) (Nat.le_add_right _ _))
  have hL_lt : packVec i0 (fun i => g i + Tguard) < B ^ i0 :=
    packVec_lt fun j hj => hgtB j (lt_trans hj hi0_lt)
  set L1 := packVec i0 (fun i => g i + Tguard)
  set L2 := packVec i0 f
  set H1 := ∑ j ∈ Finset.range (729 - (i0 + 1)), (g (i0 + 1 + j) + Tguard) * B ^ j
  set H2 := ∑ j ∈ Finset.range (729 - (i0 + 1)), f (i0 + 1 + j) * B ^ j
  have hP_eq : P = L1 + (g i0 + Tguard) * B ^ i0 + H1 * B ^ (i0 + 1) := by
    change packVec 729 (fun i => g i + Tguard) = _
    rw [hP1]; unfold packVec; rw [Finset.sum_range_succ]; rfl
  have hQ_eq : Q = L2 + f i0 * B ^ i0 + H2 * B ^ (i0 + 1) := by
    change packVec 729 f = _
    rw [hQ1]; unfold packVec; rw [Finset.sum_range_succ]; rfl
  have hfi0_le : f i0 ≤ g i0 + Tguard := by have := hf i0 hi0_lt; omega
  have hdiff_lt : g i0 + Tguard - f i0 < Tguard := by omega
  have hH_le : H2 ≤ H1 := by
    by_contra hc; push Not at hc
    have h1 : (H1 + 1) * B ^ (i0 + 1) ≤ H2 * B ^ (i0 + 1) := Nat.mul_le_mul_right _ hc
    have hlow : L1 + (g i0 + Tguard) * B ^ i0 < B ^ (i0 + 1) := by
      have : L1 + (g i0 + Tguard) * B ^ i0 < B ^ i0 + (g i0 + Tguard) * B ^ i0 :=
        Nat.add_lt_add_right hL_lt _
      have h2 : B ^ i0 + (g i0 + Tguard) * B ^ i0 = (g i0 + Tguard + 1) * B ^ i0 := by ring
      have h3 : (g i0 + Tguard + 1) * B ^ i0 ≤ B * B ^ i0 := Nat.mul_le_mul_right _ (hgtB i0 hi0_lt)
      have h4 : B * B ^ i0 = B ^ (i0 + 1) := by rw [pow_succ, mul_comm]
      omega
    have h5 : (H1 + 1) * B ^ (i0 + 1) = B ^ (i0 + 1) + H1 * B ^ (i0 + 1) := by ring
    omega
  have hD_eq : D = (L1 - L2) + (g i0 + Tguard - f i0) * B ^ i0 + (H1 - H2) * B ^ (i0 + 1) := by
    have hadd : Q + ((L1 - L2) + (g i0 + Tguard - f i0) * B ^ i0 + (H1 - H2) * B ^ (i0 + 1)) = P := by
      rw [hP_eq, hQ_eq]
      have a1 : L2 + (L1 - L2) = L1 := Nat.add_sub_of_le hL_le
      have a2 : f i0 * B ^ i0 + (g i0 + Tguard - f i0) * B ^ i0 = (g i0 + Tguard) * B ^ i0 := by
        rw [← add_mul, Nat.add_sub_of_le hfi0_le]
      have a3 : H2 * B ^ (i0 + 1) + (H1 - H2) * B ^ (i0 + 1) = H1 * B ^ (i0 + 1) := by
        rw [← add_mul, Nat.add_sub_of_le hH_le]
      linarith
    exact Nat.sub_eq_of_eq_add' hadd.symm
  have hbit_eq := congrArg (fun x => x.testBit (i0 * W + (W - 1))) hchk
  rw [Nat.testBit_and, top729_eq, testBit_packVec (fun _ _ => hTltB)] at hbit_eq
  have hdivW : (i0 * W + (W - 1)) / W = i0 := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by decide), zero_add]
  have hmodW : (i0 * W + (W - 1)) % W = W - 1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide)]
  rw [hdivW, hmodW, if_pos hi0_lt, Nat.testBit_two_pow_self, Bool.and_true] at hbit_eq
  have hD_div : D / B ^ i0 = (g i0 + Tguard - f i0) + (H1 - H2) * B := by
    rw [hD_eq, pow_succ, show (H1 - H2) * (B ^ i0 * B) = ((H1 - H2) * B) * B ^ i0 by ring,
        add_assoc, ← add_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le L1 L2) hL_lt), zero_add]
  have hD_bit : D.testBit (i0 * W + (W - 1)) = false := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
        show 2 ^ (i0 * W) = B ^ i0 by rw [mul_comm, pow_mul], hD_div, pow_W_eq]
    rw [show (H1 - H2) * (2 * Tguard) = (2 * (H1 - H2)) * Tguard by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < Tguard),
        Nat.div_eq_of_lt hdiff_lt, zero_add, Nat.and_comm 1, Nat.and_one_is_mod]
    simp
  rw [hD_bit] at hbit_eq
  exact Bool.false_ne_true hbit_eq

/-! ## 3. 6D Degree-1 Packing, Restriction, Convolution, and Real Evaluation -/

private def idx3Bool (u : Fin 6 → Bool) : ℕ :=
  ∑ e : Fin 6, (if u e then 1 else 0) * 3 ^ e.val

private lemma idx3Bool_lt (u : Fin 6 → Bool) : idx3Bool u < 365 := by
  have hle : idx3Bool u ≤ ∑ e : Fin 6, 3 ^ e.val :=
    Finset.sum_le_sum fun e _ => by cases u e <;> simp
  have hsum : ∑ e : Fin 6, 3 ^ e.val = 364 := by decide
  omega

private lemma digit3_sum6 (d : ℕ → ℕ) (hd : ∀ k < 6, d k < 3) (e : Fin 6) :
    digit3 (∑ k ∈ Finset.range 6, d k * 3 ^ k) e.val = d e.val := by
  unfold digit3
  have hrange6 : Finset.range 6 = Finset.range (e.val + (1 + (6 - (e.val + 1)))) := by congr 1; omega
  rw [hrange6, Finset.sum_range_add, Finset.sum_range_add]
  have hlo_all : ∀ m ≤ 6, ∑ x ∈ Finset.range m, d x * 3 ^ x < 3 ^ m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ]
      have h1' := ih (by omega)
      have hdm : d m ≤ 2 := by have := hd m (by omega); omega
      have h2' : d m * 3 ^ m ≤ 2 * 3 ^ m := Nat.mul_le_mul_right _ hdm
      rw [pow_succ]; omega
  have hlo_lt := hlo_all e.val (by omega)
  simp only [Finset.range_one, Finset.sum_singleton, add_zero]
  have hhi_eq : ∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) =
      (∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3) * 3 ^ e.val := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [pow_add, pow_add, pow_one]; ring
  rw [show ∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + (1 + x)) * 3 ^ (e.val + (1 + x)) =
      ∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ (e.val + 1 + x) from
      Finset.sum_congr rfl fun x _ => by rw [add_assoc], hhi_eq, ← add_mul,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have h3mul : ∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x * 3 =
      (∑ x ∈ Finset.range (6 - (e.val + 1)), d (e.val + 1 + x) * 3 ^ x) * 3 := by rw [Finset.sum_mul]
  rw [h3mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd e.val e.isLt)]

private lemma digit3_idx3Bool (u : Fin 6 → Bool) (e : Fin 6) :
    digit3 (idx3Bool u) e.val = if u e then 1 else 0 := by
  let d : ℕ → ℕ := fun k => if h : k < 6 then (if u ⟨k, h⟩ then 1 else 0) else 0
  have hs : idx3Bool u = ∑ k ∈ Finset.range 6, d k * 3 ^ k := by
    unfold idx3Bool; rw [← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
    apply Finset.sum_congr rfl; intro k _; simp [d, k.isLt]
  rw [hs, digit3_sum6 d (fun k hk => by simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> decide) e]
  simp [d, e.isLt]

private lemma idx3Bool_inj : Function.Injective idx3Bool := by
  intro u v h; funext e
  have hd := congrArg (fun x => digit3 x e.val) h
  rw [digit3_idx3Bool, digit3_idx3Bool] at hd
  cases hu : u e <;> cases hv : v e <;> simp [hu, hv] at hd ⊢

private def embed1 (f : (Fin 6 → Bool) → ℕ) (w : ℕ) : ℕ :=
  if ∀ e : Fin 6, digit3 w e.val < 2 then f (fun e => digit3 w e.val == 1) else 0

private lemma digit3_lt_three (w e : ℕ) : digit3 w e < 3 := Nat.mod_lt _ (by decide)

private lemma base3_reconstruct : ∀ (k n : ℕ), n < 3 ^ k → n = ∑ e ∈ Finset.range k, digit3 n e * 3 ^ e
  | 0, n, hn => by simp at hn; simp [hn]
  | k + 1, n, hn => by
    have hdiv_lt : n / 3 < 3 ^ k := by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn
    have hrec := base3_reconstruct k (n / 3) hdiv_lt
    rw [Finset.sum_range_succ']
    simp only [digit3, pow_zero, Nat.div_one, mul_one]
    have hshift : ∑ x ∈ Finset.range k, (n / 3 ^ (x + 1) % 3) * 3 ^ (x + 1) =
        3 * ∑ x ∈ Finset.range k, digit3 (n / 3) x * 3 ^ x := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      unfold digit3; rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ x)]; ring
    rw [hshift, ← hrec, Nat.div_add_mod]

private lemma eq_idx3Bool_of_digits_lt_two {w : ℕ} (hw : w < 729) (h : ∀ e : Fin 6, digit3 w e.val < 2) :
    w = idx3Bool (fun e => digit3 w e.val == 1) := by
  conv_lhs => rw [base3_reconstruct 6 w hw, ← Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e)]
  unfold idx3Bool
  apply Finset.sum_congr rfl; intro e _
  have he := h e
  rcases (by omega : digit3 w e.val = 0 ∨ digit3 w e.val = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma embed1_idx3Bool (f : (Fin 6 → Bool) → ℕ) (u : Fin 6 → Bool) :
    embed1 f (idx3Bool u) = f u := by
  unfold embed1
  have h : ∀ e : Fin 6, digit3 (idx3Bool u) e.val < 2 := fun e => by
    rw [digit3_idx3Bool]; cases u e <;> decide
  rw [if_pos h]
  congr 1; funext e; rw [digit3_idx3Bool]; cases u e <;> rfl

private def pack1 (f : (Fin 6 → Bool) → ℕ) : ℕ := packVec 729 (embed1 f)

private lemma pack1_eq_sum (f : (Fin 6 → Bool) → ℕ) :
    pack1 f = ∑ u : Fin 6 → Bool, f u * B ^ idx3Bool u := by
  unfold pack1 packVec
  have hsub : Finset.image idx3Bool Finset.univ ⊆ Finset.range 729 := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (lt_trans (idx3Bool_lt u) (by decide))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun u _ v _ h => idx3Bool_inj h)]
    apply Finset.sum_congr rfl; intro u _; rw [embed1_idx3Bool]
  · intro w hw hnot
    have hfail : ¬ (∀ e : Fin 6, digit3 w e.val < 2) := by
      intro hall; apply hnot
      refine Finset.mem_image.mpr ⟨fun e => digit3 w e.val == 1, Finset.mem_univ _, ?_⟩
      exact (eq_idx3Bool_of_digits_lt_two (Finset.mem_range.mp hw) hall).symm
    rw [embed1, if_neg hfail]; simp

private lemma pack1_add (f g : (Fin 6 → Bool) → ℕ) :
    pack1 f + pack1 g = pack1 (fun u => f u + g u) := by
  rw [pack1_eq_sum, pack1_eq_sum, pack1_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma pack1_mul_left (c : ℕ) (f : (Fin 6 → Bool) → ℕ) :
    c * pack1 f = pack1 (fun u => c * f u) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; ring

private lemma laneMask3_eq (k : Fin 6) :
    laneMask3 k.val = packVec 729 (fun w =>
      if (∀ e : Fin 6, digit3 w e.val < 2) ∧ digit3 w k.val = 0 then B - 1 else 0) := by
  let g : ℕ → ℕ → ℕ := fun e d => if d = 0 then 1 else if d = 1 ∧ e ≠ k.val then 1 else 0
  have h := kron6_packVec (B - 1) g
  have hrew : laneMask3 k.val =
      kron6 (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) (B - 1) := by
    have hstep_eq : (fun e acc => if e == k.val then acc else acc + acc * powB3 e) =
        (fun e acc => g e 0 * acc + (g e 1 * acc) * powB3 e + (g e 2 * acc) * (powB3 e * powB3 e)) := by
      funext e acc; by_cases he : e = k.val <;> simp [g, he]
    unfold laneMask3; rw [hstep_eq]
  rw [hrew, h]
  apply packVec_congr; intro w _
  by_cases hcond : (∀ e : Fin 6, digit3 w e.val < 2) ∧ digit3 w k.val = 0
  · rw [if_pos hcond]
    have hp1 : ∏ e : Fin 6, g e.val (digit3 w e.val) = 1 := by
      apply Finset.prod_eq_one; intro e _
      have := hcond.1 e
      by_cases he0 : digit3 w e.val = 0
      · simp [g, he0]
      · have he1 : digit3 w e.val = 1 := by omega
        have hne : e.val ≠ k.val := fun h => he0 (h ▸ hcond.2)
        simp [g, he1, hne]
    rw [hp1, mul_one]
  · rw [if_neg hcond]
    have hex : ∃ e : Fin 6, g e.val (digit3 w e.val) = 0 := by
      by_cases hall : ∀ e : Fin 6, digit3 w e.val < 2
      · have hne : digit3 w k.val ≠ 0 := fun h => hcond ⟨hall, h⟩
        exact ⟨k, by simp [g, hne]⟩
      · push Not at hall; obtain ⟨e, he⟩ := hall
        have he2 : digit3 w e.val = 2 := by have := digit3_lt_three w e.val; omega
        exact ⟨e, by simp [g, he2]⟩
    obtain ⟨e, he⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ e) he, mul_zero]

private lemma getMask_eq (k : Fin 6) : getMask k.val = laneMask3 k.val := by fin_cases k <;> rfl

private def restrictFun (k : Fin 6) (l r : ℕ) (f : (Fin 6 → Bool) → ℕ) (u : Fin 6 → Bool) : ℕ :=
  if u k then (64 - r) * f (Function.update u k false) + r * f u
  else (64 - l) * f u + l * f (Function.update u k true)

private lemma restrict1_pack1 {k : Fin 6} {l r : ℕ} {f : (Fin 6 → Bool) → ℕ}
    (hf : ∀ u, f u < B) :
    restrict1 k.val l r (pack1 f) = pack1 (restrictFun k l r f) := by
  have hltB : ∀ w < 729, embed1 f w < B := fun w _ => by
    unfold embed1; split_ifs; exact hf _; decide
  have hmk : getMask k.val = packVec 729 (fun w =>
      if ((∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) := by
    rw [getMask_eq, laneMask3_eq]; apply packVec_congr; intro w _; simp
  unfold restrict1
  rw [hmk, powB3_eq k, pow3_eq_three_pow k]
  have ha : pack1 f &&& packVec 729 (fun w =>
      if ((∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f u) := by
    unfold pack1; rw [packVec_land_mask hltB]
    apply packVec_congr; intro w _; unfold embed1
    by_cases hall : ∀ e : Fin 6, digit3 w e.val < 2
    · by_cases hk0 : digit3 w k.val = 0
      · have hcond : (decide (∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by
          simp [hall, hk0]
        rw [if_pos hcond, if_pos hall, if_pos hall]
        have hk0' : (digit3 w k.val == 1) = false := by rw [hk0]; rfl
        simp [hk0']
      · have hcond : (decide (∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          simp [hall, hk0]
        rw [if_neg (by rw [hcond]; decide), if_pos hall]
        have hk1 : digit3 w k.val = 1 := by have := hall k; omega
        simp [hk1]
    · have hcond : (decide (∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
        rw [decide_eq_false hall]; rfl
      rw [if_neg (by rw [hcond]; decide), if_neg hall]
  have hb : (pack1 f / 2 ^ (3 ^ k.val * W)) &&& packVec 729 (fun w =>
      if ((∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) then B - 1 else 0) =
      pack1 (fun u => if u k then 0 else f (Function.update u k true)) := by
    unfold pack1; rw [packVec_div_pow_shift hltB, packVec_land_mask]
    · apply packVec_congr; intro w hw
      by_cases hcond : (∀ e : Fin 6, digit3 w e.val < 2) ∧ digit3 w k.val = 0
      · have hcondB : ((∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) = true := by simp [hcond]
        rw [if_pos hcondB]
        have hw_eq := eq_idx3Bool_of_digits_lt_two hw hcond.1
        set u : Fin 6 → Bool := fun e => digit3 w e.val == 1
        have huk : u k = false := by simp [u, hcond.2]
        have hidx_add : w + 3 ^ k.val = idx3Bool (Function.update u k true) := by
          rw [hw_eq]; unfold idx3Bool
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k true x then 1 else 0) * 3 ^ x.val =
              ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
            Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Function.update_self, huk]; simp; ring
        have hlt_add : w + 3 ^ k.val < 729 := by rw [hidx_add]; exact lt_trans (idx3Bool_lt _) (by decide)
        rw [if_pos hlt_add, hidx_add, embed1_idx3Bool, hw_eq, embed1_idx3Bool]; simp [huk]
      · have hcondB : ((∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0)) = false := by
          cases hbv : (decide (∀ e : Fin 6, digit3 w e.val < 2) && (digit3 w k.val == 0))
          · rfl
          · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbv; exact hcond hbv
        rw [if_neg (by rw [hcondB]; decide)]; unfold embed1
        split_ifs with h1
        · have hne : digit3 w k.val ≠ 0 := fun h0 => hcond ⟨h1, h0⟩
          have hk1 : digit3 w k.val = 1 := by have := h1 k; omega
          simp [hk1]
        · rfl
    · intro i _; split_ifs with h; exact hltB _ h; decide
  dsimp only
  rw [ha, hb, pack1_mul_left, pack1_mul_left, pack1_mul_left, pack1_mul_left,
      pack1_add, pack1_add, pack1_eq_sum, pack1_eq_sum, pack1_eq_sum]
  have hB : 2 ^ (3 ^ k.val * W) = B ^ (3 ^ k.val) := by rw [mul_comm, pow_mul]
  rw [hB, Finset.sum_mul]
  have hS1 : ∑ u : Fin 6 → Bool, ((64 - l) * (if u k then 0 else f u) + l * (if u k then 0 else f (Function.update u k true))) * B ^ idx3Bool u =
      ∑ u : Fin 6 → Bool, if u k then 0 else ((64 - l) * f u + l * f (Function.update u k true)) * B ^ idx3Bool u := by
    apply Finset.sum_congr rfl; intro u _; cases u k <;> simp
  have hS2 : ∑ u : Fin 6 → Bool, ((64 - r) * (if u k then 0 else f u) + r * (if u k then 0 else f (Function.update u k true))) *
        B ^ idx3Bool u * B ^ 3 ^ k.val =
      ∑ u : Fin 6 → Bool, if u k then ((64 - r) * f (Function.update u k false) + r * f u) * B ^ idx3Bool u else 0 := by
    let fl : (Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
      { toFun := fun u => Function.update u k (!u k)
        invFun := fun u => Function.update u k (!u k)
        left_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi]
        right_inv := fun u => by ext i; by_cases hi : i = k <;> simp [hi] }
    rw [← Equiv.sum_comp fl]
    apply Finset.sum_congr rfl; intro u _
    simp only [fl, Equiv.coe_fn_mk]
    cases huk : u k
    · simp
    · simp only [Bool.not_true, Function.update_self, Bool.false_eq_true, ↓reduceIte]
      have hupd : Function.update (Function.update u k false) k true = u := by
        ext i; by_cases hi : i = k <;> simp [hi, huk]
      rw [hupd, mul_assoc, ← pow_add]
      have hidx : idx3Bool (Function.update u k false) + 3 ^ k.val = idx3Bool u := by
        unfold idx3Bool
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ x ∈ Finset.univ.erase k, (if Function.update u k false x then 1 else 0) * 3 ^ x.val =
            ∑ x ∈ Finset.univ.erase k, (if u x then 1 else 0) * 3 ^ x.val :=
          Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Function.update_self, huk]; simp; ring
      rw [hidx]
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  unfold restrictFun; cases u k <;> simp

private lemma restrictFun_le {k : Fin 6} {l r M : ℕ} {f : (Fin 6 → Bool) → ℕ}
    (hl : l ≤ 64) (hr : r ≤ 64) (hf : ∀ u, f u ≤ M) (u : Fin 6 → Bool) :
    restrictFun k l r f u ≤ 64 * M := by
  unfold restrictFun
  split_ifs
  · have h1 := Nat.mul_le_mul_left (64 - r) (hf (Function.update u k false))
    have h2 := Nat.mul_le_mul_left r (hf u)
    have h3 : (64 - r) * M + r * M = 64 * M := by rw [← add_mul, Nat.sub_add_cancel hr]
    omega
  · have h1 := Nat.mul_le_mul_left (64 - l) (hf u)
    have h2 := Nat.mul_le_mul_left l (hf (Function.update u k true))
    have h3 : (64 - l) * M + l * M = 64 * M := by rw [← add_mul, Nat.sub_add_cancel hl]
    omega

private def conv (f g : (Fin 6 → Bool) → ℕ) (w : ℕ) : ℕ :=
  ∑ u : Fin 6 → Bool, ∑ v : Fin 6 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0

private lemma pack1_mul (f g : (Fin 6 → Bool) → ℕ) :
    pack1 f * pack1 g = packVec 729 (conv f g) := by
  rw [pack1_eq_sum, pack1_eq_sum, Finset.sum_mul_sum]
  unfold packVec conv
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  have h1 : ∀ u : Fin 6 → Bool,
      ∑ w ∈ Finset.range 729, ∑ v : Fin 6 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0) * B ^ w =
      ∑ v : Fin 6 → Bool, f u * B ^ idx3Bool u * (g v * B ^ idx3Bool v) := by
    intro u; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 729 :=
      Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
    rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
    · simp only [↓reduceIte, pow_add]; ring
    · intro w _ hne; simp [hne.symm]
    · intro h; exact (h hlt).elim
  exact Finset.sum_congr rfl fun u _ => (h1 u).symm

private lemma conv_le {f g : (Fin 6 → Bool) → ℕ} {Mf Mg : ℕ}
    (hf : ∀ u, f u ≤ Mf) (hg : ∀ v, g v ≤ Mg) (w : ℕ) :
    conv f g w ≤ 64 * (Mf * Mg) := by
  unfold conv
  have hinner (u : Fin 6 → Bool) :
      (∑ v : Fin 6 → Bool, if idx3Bool u + idx3Bool v = w then f u * g v else 0) ≤ Mf * Mg := by
    by_cases hex : ∃ v : Fin 6 → Bool, idx3Bool u + idx3Bool v = w
    · obtain ⟨v0, hv0⟩ := hex
      rw [Finset.sum_eq_single v0]
      · simp only [hv0, ↓reduceIte]; exact Nat.mul_le_mul (hf u) (hg v0)
      · intro v _ hne; rw [if_neg]; intro heq
        exact hne (idx3Bool_inj (Nat.add_left_cancel (heq.trans hv0.symm)))
      · intro h; exact (h (Finset.mem_univ v0)).elim
    · push Not at hex
      rw [Finset.sum_eq_zero (fun v _ => if_neg (hex v))]; exact Nat.zero_le _
  calc ∑ u : Fin 6 → Bool, ∑ v : Fin 6 → Bool, (if idx3Bool u + idx3Bool v = w then f u * g v else 0)
      ≤ ∑ _u : Fin 6 → Bool, (Mf * Mg) := Finset.sum_le_sum fun u _ => hinner u
    _ = 64 * (Mf * Mg) := by simp

private def maskFun6 (m : ℕ) (u : Fin 6 → Bool) : ℕ :=
  if m.testBit (Profile.key u) then 1 else 0

private lemma key_eq_sum : ∀ (n : ℕ) (v : Fin n → Bool),
    Profile.key v = ∑ e : Fin n, if v e then 2 ^ e.val else 0
  | 0, _ => by simp [Profile.key]
  | n + 1, v => by
    rw [Profile.key, Fin.sum_univ_succ, key_eq_sum n]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
    have htail : ∑ x : Fin n, (if v x.succ then 2 ^ x.val * 2 else 0) =
        2 * ∑ x : Fin n, if v x.succ then 2 ^ x.val else 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    rw [htail]

private lemma packMask6_eq_pack1 (m : ℕ) : packMask6 m = pack1 (maskFun6 m) := by
  rw [pack1_eq_sum]
  have haux : ∀ (k : ℕ) (hk : k ≤ 6) (idx : ℕ),
      packAux k m idx (2 ^ (6 - k)) =
      ∑ u : Fin 6 → Bool,
        if (∀ e : Fin 6, e.val < 6 - k → u e = false) then
          (if (m / 2 ^ (idx + ∑ e : Fin 6, if 6 - k ≤ e.val then (if u e then 2 ^ e.val else 0) else 0)) % 2 = 1 then 1 else 0) *
          B ^ (∑ e : Fin 6, if 6 - k ≤ e.val then (if u e then 3 ^ e.val else 0) else 0)
        else 0 := by
    intro k; induction k with
    | zero =>
      intro _ idx; unfold packAux
      rw [Finset.sum_eq_single (fun _ : Fin 6 => false)]
      · simp
      · intro u _ hne; rw [if_neg]; intro hall; apply hne; funext e; exact hall e e.isLt
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk idx
      have hk' : k ≤ 6 := by omega
      have hpos : 6 - (k + 1) < 6 := by omega
      let j : Fin 6 := ⟨6 - (k + 1), hpos⟩
      have hstep : 2 ^ (6 - (k + 1)) + 2 ^ (6 - (k + 1)) = 2 ^ (6 - k) := by
        rw [← two_mul, ← pow_succ', show 6 - (k + 1) + 1 = 6 - k by omega]
      unfold packAux; dsimp only
      rw [hstep, ih hk' idx, ih hk' (idx + 2 ^ (6 - (k + 1)))]
      have hpB : powB3 (5 - k) = B ^ (3 ^ j.val) := by
        have heq : 5 - k = j.val := by dsimp [j]; omega
        rw [heq, powB3_eq j, pow3_eq_three_pow j, mul_comm, pow_mul]
      rw [hpB, Finset.sum_mul]
      let fl : (Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
        { toFun := fun u => Function.update u j (!u j)
          invFun := fun u => Function.update u j (!u j)
          left_inv := fun u => by ext i; by_cases hi : i = j <;> simp [hi]
          right_inv := fun u => by ext i; by_cases hi : i = j <;> simp [hi] }
      conv_lhs => arg 2; rw [← Equiv.sum_comp fl]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      simp only [fl, Equiv.coe_fn_mk]
      have hge (e : Fin 6) : 6 - (k + 1) ≤ e.val ↔ e = j ∨ 6 - k ≤ e.val := by
        constructor <;> intro h
        · by_cases he : e.val = 6 - (k + 1); exact .inl (Fin.ext he); exact .inr (by omega)
        · rcases h with rfl | h
          · dsimp [j]; omega
          · omega
      have hlt_iff (e : Fin 6) : e.val < 6 - k ↔ e = j ∨ e.val < 6 - (k + 1) := by
        constructor <;> intro h
        · by_cases he : e.val = 6 - (k + 1); exact .inl (Fin.ext he); exact .inr (by omega)
        · rcases h with rfl | h
          · dsimp [j]; omega
          · omega
      by_cases hlow : ∀ e : Fin 6, e.val < 6 - (k + 1) → u e = false
      · rcases (by cases u j <;> simp : u j = false ∨ u j = true) with huj | huj
        · have hall0 : ∀ e : Fin 6, e.val < 6 - k → u e = false := fun e he => by
            rcases (hlt_iff e).mp he with rfl | h
            · exact huj
            · exact hlow e h
          have hnot1 : ¬ (∀ e : Fin 6, e.val < 6 - k → Function.update u j (!u j) e = false) := by
            intro h; have := h j (by simp [j]; omega); simp [huj] at this
          rw [if_pos hall0, if_neg hnot1, if_pos hlow, zero_mul, add_zero]
          have hs2 : (∑ e : Fin 6, if 6 - (k + 1) ≤ e.val then if u e then 2 ^ e.val else 0 else 0) =
              ∑ e : Fin 6, if 6 - k ≤ e.val then if u e then 2 ^ e.val else 0 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            by_cases he : e = j
            · subst he; simp [huj]
            · simp only [hge e, he, false_or]
          have hs3 : (∑ e : Fin 6, if 6 - (k + 1) ≤ e.val then if u e then 3 ^ e.val else 0 else 0) =
              ∑ e : Fin 6, if 6 - k ≤ e.val then if u e then 3 ^ e.val else 0 else 0 := by
            apply Finset.sum_congr rfl; intro e _
            by_cases he : e = j
            · subst he; simp [huj]
            · simp only [hge e, he, false_or]
          rw [hs2, hs3]
        · have hnot0 : ¬ (∀ e : Fin 6, e.val < 6 - k → u e = false) := by
            intro h; have := h j (by simp [j]; omega); simp [huj] at this
          have hall1 : ∀ e : Fin 6, e.val < 6 - k → Function.update u j (!u j) e = false := fun e he => by
            rcases (hlt_iff e).mp he with rfl | h
            · simp [huj]
            · rw [Function.update_of_ne (by intro h0; subst h0; simp [j] at h)]; exact hlow e h
          rw [if_neg hnot0, if_pos hall1, if_pos hlow, zero_add, mul_assoc, ← pow_add]
          have hs2 : idx + 2 ^ (6 - (k + 1)) +
              (∑ e : Fin 6, if 6 - k ≤ e.val then if Function.update u j (!u j) e then 2 ^ e.val else 0 else 0) =
              idx + ∑ e : Fin 6, if 6 - (k + 1) ≤ e.val then if u e then 2 ^ e.val else 0 else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hj0 : ¬(6 - k ≤ j.val) := by simp [j]; omega
            have hj1 : 6 - (k + 1) ≤ j.val := by simp [j]
            have hrest : ∑ x ∈ Finset.univ.erase j, (if 6 - k ≤ x.val then if Function.update u j (!u j) x then 2 ^ x.val else 0 else 0) =
                ∑ x ∈ Finset.univ.erase j, (if 6 - (k + 1) ≤ x.val then if u x then 2 ^ x.val else 0 else 0) := by
              apply Finset.sum_congr rfl; intro x hx
              have hne : x ≠ j := Finset.ne_of_mem_erase hx
              simp only [Function.update_of_ne hne, hge x, hne, false_or]
            rw [if_neg hj0, if_pos hj1, hrest, huj]; simp [j]; ring
          have hs3 : (∑ e : Fin 6, if 6 - k ≤ e.val then if Function.update u j (!u j) e then 3 ^ e.val else 0 else 0) + 3 ^ j.val =
              ∑ e : Fin 6, if 6 - (k + 1) ≤ e.val then if u e then 3 ^ e.val else 0 else 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hj0 : ¬(6 - k ≤ j.val) := by simp [j]; omega
            have hj1 : 6 - (k + 1) ≤ j.val := by simp [j]
            have hrest : ∑ x ∈ Finset.univ.erase j, (if 6 - k ≤ x.val then if Function.update u j (!u j) x then 3 ^ x.val else 0 else 0) =
                ∑ x ∈ Finset.univ.erase j, (if 6 - (k + 1) ≤ x.val then if u x then 3 ^ x.val else 0 else 0) := by
              apply Finset.sum_congr rfl; intro x hx
              have hne : x ≠ j := Finset.ne_of_mem_erase hx
              simp only [Function.update_of_ne hne, hge x, hne, false_or]
            rw [if_neg hj0, if_pos hj1, hrest, huj]; simp; ring
          rw [hs2, hs3]
      · have hnot0 : ¬ (∀ e : Fin 6, e.val < 6 - k → u e = false) :=
          fun h => hlow fun e he => h e (by omega)
        have hnot1 : ¬ (∀ e : Fin 6, e.val < 6 - k → Function.update u j (!u j) e = false) := by
          intro h; apply hlow; intro e he
          have hne : e ≠ j := by intro h0; subst h0; simp [j] at he
          have := h e (by omega); rwa [Function.update_of_ne hne] at this
        rw [if_neg hnot0, if_neg hnot1, if_neg hlow]; simp
  have h6 := haux 6 le_rfl 0
  unfold packMask6
  rw [show (1 : ℕ) = 2 ^ (6 - 6) by rfl, h6]
  apply Finset.sum_congr rfl; intro u _
  simp only [Nat.sub_self, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      Nat.zero_le, zero_add]
  congr 1
  · unfold maskFun6
    rw [key_eq_sum 6 u, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    simp only [Nat.mod_two_bne_zero]
    by_cases hmod : (m / 2 ^ ∑ e : Fin 6, if u e then 2 ^ e.val else 0) % 2 = 1
    · simp [hmod]
    · have h0 : (m / 2 ^ ∑ e : Fin 6, if u e then 2 ^ e.val else 0) % 2 = 0 := by omega
      simp [h0]
  · congr 1; unfold idx3Bool
    apply Finset.sum_congr rfl; intro e _; cases u e <;> simp

/-! ## 4. Real Multilinear & Degree-2 Bernstein Evaluation -/

noncomputable def bern1 (b : Bool) (t : ℝ) : ℝ := if b then t else 1 - t
noncomputable def bern2 (d : ℕ) (t : ℝ) : ℝ :=
  if d = 0 then (1 - t) ^ 2 else if d = 1 then t * (1 - t) else t ^ 2

noncomputable def eval1 (f : (Fin 6 → Bool) → ℕ) (y : Fin 6 → ℝ) : ℝ :=
  ∑ u : Fin 6 → Bool, (f u : ℝ) * ∏ e : Fin 6, bern1 (u e) (y e)

noncomputable def eval2 (g : ℕ → ℕ) (y : Fin 6 → ℝ) : ℝ :=
  ∑ w ∈ Finset.range 729, (g w : ℝ) * ∏ e : Fin 6, bern2 (digit3 w e.val) (y e)

private lemma eval1_add (f g : (Fin 6 → Bool) → ℕ) (y : Fin 6 → ℝ) :
    eval1 (fun u => f u + g u) y = eval1 f y + eval1 g y := by
  unfold eval1; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval1_mul_left (c : ℕ) (f : (Fin 6 → Bool) → ℕ) (y : Fin 6 → ℝ) :
    eval1 (fun u => c * f u) y = (c : ℝ) * eval1 f y := by
  unfold eval1; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _; push_cast; ring

private lemma eval1_restrictFun (k : Fin 6) {l r : ℕ} (hl : l ≤ 64) (hr : r ≤ 64)
    (f : (Fin 6 → Bool) → ℕ) (y : Fin 6 → ℝ) :
    eval1 (restrictFun k l r f) y =
    64 * eval1 f (Function.update y k ((1 - y k) * ((l : ℝ) / 64) + y k * ((r : ℝ) / 64))) := by
  unfold eval1
  have hsplit (h : (Fin 6 → Bool) → ℕ) (z : Fin 6 → ℝ) :
      ∑ u : Fin 6 → Bool, (h u : ℝ) * ∏ e : Fin 6, bern1 (u e) (z e) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 6 → Bool => u k = false),
        ((h u : ℝ) * (1 - z k) + (h (Function.update u k true) : ℝ) * z k) *
        ∏ e ∈ Finset.univ.erase k, bern1 (u e) (z e) := by
    let S0 := Finset.univ.filter (fun u : Fin 6 → Bool => u k = false)
    let S1 := Finset.univ.filter (fun u : Fin 6 → Bool => u k = true)
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; exact Bool.false_ne_true h1
    have hunion : S0 ∪ S1 = Finset.univ := by ext u; simp [S0, S1]
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have hS1 : ∑ u ∈ S1, (h u : ℝ) * ∏ e : Fin 6, bern1 (u e) (z e) =
        ∑ u ∈ S0, (h (Function.update u k true) : ℝ) * z k * ∏ e ∈ Finset.univ.erase k, bern1 (u e) (z e) := by
      refine Finset.sum_nbij (fun u => Function.update u k false) ?_ ?_ ?_ ?_
      · intro u _; simp [S0]
      · intro u hu v hv heq
        have hu1 := (Finset.mem_filter.mp hu).2; have hv1 := (Finset.mem_filter.mp hv).2
        funext i; by_cases hi : i = k
        · subst hi; exact hu1.trans hv1.symm
        · have := congrFun heq i; simpa [hi] using this
      · intro u hu
        refine ⟨Function.update u k true, by simp [S1], ?_⟩
        ext i; by_cases hi : i = k
        · subst hi; simp [(Finset.mem_filter.mp hu).2]
        · simp [hi]
      · intro u hu
        have hu1 := (Finset.mem_filter.mp hu).2
        have hupd : Function.update (Function.update u k false) k true = u := by
          ext i; by_cases hi : i = k <;> simp [hi, hu1]
        rw [hupd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        have hbk : bern1 (u k) (z k) = z k := by rw [hu1]; rfl
        have hprod : ∏ e ∈ Finset.univ.erase k, bern1 (Function.update u k false e) (z e) =
            ∏ e ∈ Finset.univ.erase k, bern1 (u e) (z e) :=
          Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
        rw [hbk, hprod]; ring
    have hS0 : ∑ u ∈ S0, (h u : ℝ) * ∏ e : Fin 6, bern1 (u e) (z e) =
        ∑ u ∈ S0, (h u : ℝ) * (1 - z k) * ∏ e ∈ Finset.univ.erase k, bern1 (u e) (z e) := by
      apply Finset.sum_congr rfl; intro u hu
      have hu0 := (Finset.mem_filter.mp hu).2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have hbk : bern1 (u k) (z k) = 1 - z k := by rw [hu0]; rfl
      rw [hbk]; ring
    rw [hS0, hS1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hsplit (restrictFun k l r f) y, hsplit f _, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u hu
  have hu0 := (Finset.mem_filter.mp hu).2
  have hprod : ∏ e ∈ Finset.univ.erase k, bern1 (u e) (Function.update y k ((1 - y k) * ((l : ℝ) / 64) + y k * ((r : ℝ) / 64)) e) =
      ∏ e ∈ Finset.univ.erase k, bern1 (u e) (y e) :=
    Finset.prod_congr rfl fun e he => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [hprod, Function.update_self]
  have hupd_f : Function.update (Function.update u k true) k false = u := by
    ext i; by_cases hi : i = k <;> simp [hi, hu0]
  unfold restrictFun
  simp only [hu0, Bool.false_eq_true, ↓reduceIte, Function.update_self, hupd_f]
  have hl' : ((64 - l : ℕ) : ℝ) = 64 - (l : ℝ) := Nat.cast_sub hl
  have hr' : ((64 - r : ℕ) : ℝ) = 64 - (r : ℝ) := Nat.cast_sub hr
  push_cast [hl', hr']; ring

private lemma eval2_conv (f g : (Fin 6 → Bool) → ℕ) (y : Fin 6 → ℝ) :
    eval2 (conv f g) y = eval1 f y * eval1 g y := by
  unfold eval2 eval1 conv
  rw [Finset.sum_mul_sum]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  have hlt : idx3Bool u + idx3Bool v ∈ Finset.range 729 :=
    Finset.mem_range.mpr (by have := idx3Bool_lt u; have := idx3Bool_lt v; omega)
  rw [Finset.sum_eq_single (idx3Bool u + idx3Bool v)]
  · simp only [↓reduceIte, Nat.cast_mul]
    have hprod : ∏ e : Fin 6, bern2 (digit3 (idx3Bool u + idx3Bool v) e.val) (y e) =
        (∏ e : Fin 6, bern1 (u e) (y e)) * ∏ e : Fin 6, bern1 (v e) (y e) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro e _
      let d : ℕ → ℕ := fun k => if h : k < 6 then (if u ⟨k, h⟩ then 1 else 0) + (if v ⟨k, h⟩ then 1 else 0) else 0
      have hsum : idx3Bool u + idx3Bool v = ∑ k ∈ Finset.range 6, d k * 3 ^ k := by
        unfold idx3Bool; rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun k => d k * 3 ^ k)]
        apply Finset.sum_congr rfl; intro k _; simp only [d, dif_pos k.isLt]; ring
      have hdig : digit3 (idx3Bool u + idx3Bool v) e.val = (if u e then 1 else 0) + (if v e then 1 else 0) := by
        rw [hsum, digit3_sum6 d (fun k hk => by simp only [d, dif_pos hk]; cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> decide) e]
        simp [d, e.isLt]
      rw [hdig]; cases u e <;> cases v e <;> simp [bern1, bern2] <;> ring
    rw [hprod]; ring
  · intro w _ hne; simp [hne.symm]
  · intro h; exact (h hlt).elim

private lemma eval2_cweights (y : Fin 6 → ℝ) :
    eval2 (fun w => 2 ^ ones3 w) y = 1 := by
  unfold eval2
  have hterm (w : ℕ) : ((2 ^ ones3 w : ℕ) : ℝ) * ∏ e : Fin 6, bern2 (digit3 w e.val) (y e) =
      ∏ e : Fin 6, (if digit3 w e.val = 1 then (2 : ℝ) else 1) * bern2 (digit3 w e.val) (y e) := by
    rw [Finset.prod_mul_distrib]; congr 1
    unfold ones3; rw [Nat.cast_pow, Nat.cast_ofNat, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro e _; split_ifs <;> simp
  simp_rw [hterm]
  let enc : (Fin 6 → Fin 3) → ℕ := fun d => ∑ e : Fin 6, (d e).val * 3 ^ e.val
  have henc_lt (d : Fin 6 → Fin 3) : enc d < 729 := by
    have hle : enc d ≤ ∑ e : Fin 6, 2 * 3 ^ e.val :=
      Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ (by omega)
    have hsum : ∑ e : Fin 6, 2 * 3 ^ e.val = 728 := by decide
    omega
  have hdig (d : Fin 6 → Fin 3) (e : Fin 6) : digit3 (enc d) e.val = (d e).val := by
    let f : ℕ → ℕ := fun k => if h : k < 6 then (d ⟨k, h⟩).val else 0
    have hs : enc d = ∑ k ∈ Finset.range 6, f k * 3 ^ k := by
      unfold enc; rw [← Fin.sum_univ_eq_sum_range (fun k => f k * 3 ^ k)]
      apply Finset.sum_congr rfl; intro k _; simp [f, k.isLt]
    rw [hs, digit3_sum6 f (fun k hk => by simp only [f, dif_pos hk]; exact (d ⟨k, hk⟩).isLt) e]
    simp [f, e.isLt]
  have hbij : ∑ w ∈ Finset.range 729, ∏ e : Fin 6, (if digit3 w e.val = 1 then (2 : ℝ) else 1) * bern2 (digit3 w e.val) (y e) =
      ∑ d : Fin 6 → Fin 3, ∏ e : Fin 6, (if (d e).val = 1 then (2 : ℝ) else 1) * bern2 (d e).val (y e) := by
    refine (Finset.sum_nbij enc ?_ ?_ ?_ ?_).symm
    · intro d _; exact Finset.mem_range.mpr (henc_lt d)
    · intro d1 _ d2 _ heq; funext e
      have := congrArg (fun x => digit3 x e.val) heq
      rw [hdig, hdig] at this; exact Fin.ext this
    · intro w hw
      refine ⟨fun e => ⟨digit3 w e.val, digit3_lt_three w e.val⟩, Finset.mem_univ _, ?_⟩
      dsimp only [enc]
      rw [Fin.sum_univ_eq_sum_range (fun e => digit3 w e * 3 ^ e), ← base3_reconstruct 6 w (Finset.mem_range.mp hw)]
    · intro d _; apply Finset.prod_congr rfl; intro e _; rw [hdig]
  rw [hbij, ← Fintype.prod_sum (fun (e : Fin 6) (d : Fin 3) => (if d.val = 1 then (2 : ℝ) else 1) * bern2 d.val (y e))]
  apply Finset.prod_eq_one; intro e _
  rw [Fin.sum_univ_three]; simp [bern2]; ring

private lemma eval2_le_of_le {f g : ℕ → ℕ} {y : Fin 6 → ℝ}
    (hy : ∀ e, y e ∈ Set.Icc (0 : ℝ) 1) (hle : ∀ w < 729, f w ≤ g w) :
    eval2 f y ≤ eval2 g y := by
  unfold eval2
  apply Finset.sum_le_sum; intro w hw
  have hp : 0 ≤ ∏ e : Fin 6, bern2 (digit3 w e.val) (y e) :=
    Finset.prod_nonneg fun e _ => by
      have h0 := (hy e).1; have h1 := (hy e).2
      unfold bern2; split_ifs <;> nlinarith
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle w (Finset.mem_range.mp hw))) hp

private lemma eval2_mul_left (c : ℕ) (f : ℕ → ℕ) (y : Fin 6 → ℝ) :
    eval2 (fun w => c * f w) y = (c : ℝ) * eval2 f y := by
  unfold eval2; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro w _; push_cast; ring

/-! ## 5. Scalar `qmaxN`, Leaf Soundness, and Tree Soundness -/

private lemma qmaxN_sound {l r M : ℕ} {x : ℝ} (hM : 0 < M) (hl : l ≤ r) (hr : r ≤ M)
    (hx1 : (l : ℝ) / M ≤ x) (hx2 : x ≤ (r : ℝ) / M) :
    4 * (M : ℝ) ^ 2 * (x * (1 - x)) ≤ (qmaxN l r M : ℝ) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hxL : (l : ℝ) ≤ M * x := ((div_le_iff₀ hMp).mp hx1).trans_eq (mul_comm _ _)
  have hxR : M * x ≤ (r : ℝ) := (mul_comm _ _).trans_le ((le_div_iff₀ hMp).mp hx2)
  unfold qmaxN
  split_ifs with h1 h2
  · have h1' : 2 * (r : ℝ) ≤ M := by exact_mod_cast h1
    have hsub : ((M - r : ℕ) : ℝ) = M - r := Nat.cast_sub hr
    push_cast [hsub]; nlinarith
  · have h2' : (M : ℝ) ≤ 2 * l := by exact_mod_cast h2
    have hsub : ((M - l : ℕ) : ℝ) = M - l := Nat.cast_sub (hl.trans hr)
    push_cast [hsub]; nlinarith
  · push_cast; nlinarith [sq_nonneg ((M : ℝ) - 2 * M * x)]

private lemma qmaxN_le {l r M : ℕ} (hl : l ≤ r) (hr : r ≤ M) : qmaxN l r M ≤ M * M := by
  unfold qmaxN
  split_ifs with h1 h2
  · have hnn : (0 : ℤ) ≤ (M - 2 * r : ℤ) ^ 2 := sq_nonneg _
    have hcast : ((M - r : ℕ) : ℤ) = (M : ℤ) - (r : ℤ) := Int.ofNat_sub hr
    zify [hcast]; nlinarith
  · have hnn : (0 : ℤ) ≤ (M - 2 * l : ℤ) ^ 2 := sq_nonneg _
    have hcast : ((M - l : ℕ) : ℤ) = (M : ℤ) - (l : ℤ) := Int.ofNat_sub (hl.trans hr)
    zify [hcast]; nlinarith
  · exact le_rfl

noncomputable def H19258 (p : Fin 9 → ℝ) : ℝ :=
  p 0 * p 1 * p 2 * eval1 (maskFun6 H4Bits) (fun j => p ⟨j.val + 3, by omega⟩)

noncomputable def xFactor (s : Fin 8) (x0 x1 x2 : ℝ) : ℝ :=
  match s with
  | 0 => 1 - x0 * x1 * x2
  | 1 => 1 - x0
  | 2 => 1 - x1
  | 3 => (1 - x0) * (1 - x1)
  | 4 => 1 - x2
  | 5 => (1 - x0) * (1 - x2)
  | 6 => (1 - x1) * (1 - x2)
  | 7 => (1 - x0) * (1 - x1) * (1 - x2)

noncomputable def T19258 (p : Fin 9 → ℝ) : ℝ :=
  ∑ s : Fin 8, xFactor s (p 0) (p 1) (p 2) * eval1 (maskFun6 (TSBits s)) (fun j => p ⟨j.val + 3, by omega⟩)

set_option maxHeartbeats 800000 in
private lemma checkLeaf_sound {l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ}
    {p : Fin 9 → ℝ}
    (hl0 : l0 ≤ r0) (hl1 : l1 ≤ r1) (hl2 : l2 ≤ r2) (hl3 : l3 ≤ r3) (hl4 : l4 ≤ r4)
    (hl5 : l5 ≤ r5) (hl6 : l6 ≤ r6) (hl7 : l7 ≤ r7) (hl8 : l8 ≤ r8)
    (hr0 : r0 ≤ 64) (hr1 : r1 ≤ 64) (hr2 : r2 ≤ 64) (hr3 : r3 ≤ 64) (hr4 : r4 ≤ 64)
    (hr5 : r5 ≤ 64) (hr6 : r6 ≤ 64) (hr7 : r7 ≤ 64) (hr8 : r8 ≤ 64)
    (hp0 : p 0 ∈ Set.Icc ((l0 : ℝ) / 64) ((r0 : ℝ) / 64))
    (hp1 : p 1 ∈ Set.Icc ((l1 : ℝ) / 64) ((r1 : ℝ) / 64))
    (hp2 : p 2 ∈ Set.Icc ((l2 : ℝ) / 64) ((r2 : ℝ) / 64))
    (hp3 : p 3 ∈ Set.Icc ((l3 : ℝ) / 64) ((r3 : ℝ) / 64))
    (hp4 : p 4 ∈ Set.Icc ((l4 : ℝ) / 64) ((r4 : ℝ) / 64))
    (hp5 : p 5 ∈ Set.Icc ((l5 : ℝ) / 64) ((r5 : ℝ) / 64))
    (hp6 : p 6 ∈ Set.Icc ((l6 : ℝ) / 64) ((r6 : ℝ) / 64))
    (hp7 : p 7 ∈ Set.Icc ((l7 : ℝ) / 64) ((r7 : ℝ) / 64))
    (hp8 : p 8 ∈ Set.Icc ((l8 : ℝ) / 64) ((r8 : ℝ) / 64))
    (hchk : checkLeaf l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 = true) :
    H19258 p * T19258 p ≤ 967 / 50000 := by
  set q0 := qmaxN l0 r0 64
  set q1 := qmaxN l1 r1 64
  set q2 := qmaxN l2 r2 64
  set c0 := 16 * qmaxN (l0 * l1 * l2) (r0 * r1 * r2) 262144
  set e0 := 256 * r0
  set e1 := 256 * r1
  set e2 := 256 * r2
  set c1 := q0 * e1 * e2
  set c2 := e0 * q1 * e2
  set c3 := q0 * q1 * e2
  set c4 := e0 * e1 * q2
  set c5 := q0 * e1 * q2
  set c6 := e0 * q1 * q2
  set c7 := q0 * q1 * q2
  have hq0_le : q0 ≤ 64 * 64 := qmaxN_le hl0 hr0
  have hq1_le : q1 ≤ 64 * 64 := qmaxN_le hl1 hr1
  have hq2_le : q2 ≤ 64 * 64 := qmaxN_le hl2 hr2
  have he0_le : e0 ≤ 256 * 64 := Nat.mul_le_mul_left _ hr0
  have he1_le : e1 ≤ 256 * 64 := Nat.mul_le_mul_left _ hr1
  have he2_le : e2 ≤ 256 * 64 := Nat.mul_le_mul_left _ hr2
  have hc0_le : c0 ≤ 64 * 64 ^ 6 := by
    have hmul_lr : l0 * l1 * l2 ≤ r0 * r1 * r2 := Nat.mul_le_mul (Nat.mul_le_mul hl0 hl1) hl2
    have hmul_r : r0 * r1 * r2 ≤ 262144 := by
      have : r0 * r1 * r2 ≤ 64 * 64 * 64 := Nat.mul_le_mul (Nat.mul_le_mul hr0 hr1) hr2; omega
    calc c0 = 16 * qmaxN (l0 * l1 * l2) (r0 * r1 * r2) 262144 := rfl
      _ ≤ 16 * (262144 * 262144) := Nat.mul_le_mul_left _ (qmaxN_le hmul_lr hmul_r)
      _ ≤ 64 * 64 ^ 6 := by decide
  have hc_le_aux (a b d : ℕ) (ha : a ≤ 256 * 64) (hb : b ≤ 256 * 64) (hd : d ≤ 256 * 64) :
      a * b * d ≤ 64 * 64 ^ 6 := by
    calc a * b * d ≤ (256 * 64) * (256 * 64) * (256 * 64) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hd
      _ = 64 * 64 ^ 6 := by decide
  have hq0' : q0 ≤ 256 * 64 := le_trans hq0_le (by decide)
  have hq1' : q1 ≤ 256 * 64 := le_trans hq1_le (by decide)
  have hq2' : q2 ≤ 256 * 64 := le_trans hq2_le (by decide)
  have hc1_le : c1 ≤ 64 * 64 ^ 6 := hc_le_aux q0 e1 e2 hq0' he1_le he2_le
  have hc2_le : c2 ≤ 64 * 64 ^ 6 := hc_le_aux e0 q1 e2 he0_le hq1' he2_le
  have hc3_le : c3 ≤ 64 * 64 ^ 6 := hc_le_aux q0 q1 e2 hq0' hq1' he2_le
  have hc4_le : c4 ≤ 64 * 64 ^ 6 := hc_le_aux e0 e1 q2 he0_le he1_le hq2'
  have hc5_le : c5 ≤ 64 * 64 ^ 6 := hc_le_aux q0 e1 q2 hq0' he1_le hq2'
  have hc6_le : c6 ≤ 64 * 64 ^ 6 := hc_le_aux e0 q1 q2 he0_le hq1' hq2'
  have hc7_le : c7 ≤ 64 * 64 ^ 6 := hc_le_aux q0 q1 q2 hq0' hq1' hq2'
  have hp0_nn : 0 ≤ p 0 := le_trans (by positivity) hp0.1
  have hp1_nn : 0 ≤ p 1 := le_trans (by positivity) hp1.1
  have hp2_nn : 0 ≤ p 2 := le_trans (by positivity) hp2.1
  have hp0_1 : p 0 ≤ 1 := hp0.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr0)
  have hp1_1 : p 1 ≤ 1 := hp1.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr1)
  have hp2_1 : p 2 ≤ 1 := hp2.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr2)
  have hbq0 : 4 * (64 : ℝ) ^ 2 * (p 0 * (1 - p 0)) ≤ (q0 : ℝ) := qmaxN_sound (by decide) hl0 hr0 hp0.1 hp0.2
  have hbq1 : 4 * (64 : ℝ) ^ 2 * (p 1 * (1 - p 1)) ≤ (q1 : ℝ) := qmaxN_sound (by decide) hl1 hr1 hp1.1 hp1.2
  have hbq2 : 4 * (64 : ℝ) ^ 2 * (p 2 * (1 - p 2)) ≤ (q2 : ℝ) := qmaxN_sound (by decide) hl2 hr2 hp2.1 hp2.2
  have hbe0 : 4 * (64 : ℝ) ^ 2 * p 0 ≤ (e0 : ℝ) := by
    have : p 0 ≤ (r0 : ℝ) / 64 := hp0.2; push_cast [e0]; linarith
  have hbe1 : 4 * (64 : ℝ) ^ 2 * p 1 ≤ (e1 : ℝ) := by
    have : p 1 ≤ (r1 : ℝ) / 64 := hp1.2; push_cast [e1]; linarith
  have hbe2 : 4 * (64 : ℝ) ^ 2 * p 2 ≤ (e2 : ℝ) := by
    have : p 2 ≤ (r2 : ℝ) / 64 := hp2.2; push_cast [e2]; linarith
  have hS_bound (s : Fin 8) :
      (64 * 64 ^ 6 : ℝ) * (p 0 * p 1 * p 2 * xFactor s (p 0) (p 1) (p 2)) ≤
      ((match s with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7) : ℝ) := by
    have hnn0 : 0 ≤ 4 * (64 : ℝ) ^ 2 * (p 0 * (1 - p 0)) := by nlinarith
    have hnn1 : 0 ≤ 4 * (64 : ℝ) ^ 2 * (p 1 * (1 - p 1)) := by nlinarith
    have hnn2 : 0 ≤ 4 * (64 : ℝ) ^ 2 * (p 2 * (1 - p 2)) := by nlinarith
    have hne0 : 0 ≤ 4 * (64 : ℝ) ^ 2 * p 0 := by positivity
    have hne1 : 0 ≤ 4 * (64 : ℝ) ^ 2 * p 1 := by positivity
    have hne2 : 0 ≤ 4 * (64 : ℝ) ^ 2 * p 2 := by positivity
    have hq0_nn : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
    have hq1_nn : (0 : ℝ) ≤ q1 := Nat.cast_nonneg _
    have hq2_nn : (0 : ℝ) ≤ q2 := Nat.cast_nonneg _
    have he0_nn : (0 : ℝ) ≤ e0 := Nat.cast_nonneg _
    have he1_nn : (0 : ℝ) ≤ e1 := Nat.cast_nonneg _
    have he2_nn : (0 : ℝ) ≤ e2 := Nat.cast_nonneg _
    fin_cases s
    · have hmul_lr : l0 * l1 * l2 ≤ r0 * r1 * r2 := Nat.mul_le_mul (Nat.mul_le_mul hl0 hl1) hl2
      have hmul_r : r0 * r1 * r2 ≤ 262144 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul hr0 hr1) hr2; omega
      have hprodL : ((l0 * l1 * l2 : ℕ) : ℝ) / (262144 : ℕ) ≤ p 0 * p 1 * p 2 := by
        have h1 : (l0 : ℝ) / 64 * ((l1 : ℝ) / 64) ≤ p 0 * p 1 :=
          mul_le_mul hp0.1 hp1.1 (by positivity) hp0_nn
        have h2 : (l0 : ℝ) / 64 * ((l1 : ℝ) / 64) * ((l2 : ℝ) / 64) ≤ p 0 * p 1 * p 2 :=
          mul_le_mul h1 hp2.1 (by positivity) (mul_nonneg hp0_nn hp1_nn)
        push_cast; linarith
      have hprodR : p 0 * p 1 * p 2 ≤ ((r0 * r1 * r2 : ℕ) : ℝ) / (262144 : ℕ) := by
        have h1 : p 0 * p 1 ≤ (r0 : ℝ) / 64 * ((r1 : ℝ) / 64) :=
          mul_le_mul hp0.2 hp1.2 hp1_nn (by positivity)
        have h2 : p 0 * p 1 * p 2 ≤ (r0 : ℝ) / 64 * ((r1 : ℝ) / 64) * ((r2 : ℝ) / 64) :=
          mul_le_mul h1 hp2.2 hp2_nn (by positivity)
        push_cast; linarith
      have hqm := qmaxN_sound (by decide : 0 < 262144) hmul_lr hmul_r hprodL hprodR
      dsimp only [xFactor]; push_cast [c0] at hqm ⊢; linarith
    · dsimp only [xFactor]; push_cast [c1]
      have h1 := mul_le_mul (mul_le_mul hbq0 hbe1 hne1 hq0_nn) hbe2 hne2 (mul_nonneg hq0_nn he1_nn); linarith
    · dsimp only [xFactor]; push_cast [c2]
      have h1 := mul_le_mul (mul_le_mul hbe0 hbq1 hnn1 he0_nn) hbe2 hne2 (mul_nonneg he0_nn hq1_nn); linarith
    · dsimp only [xFactor]; push_cast [c3]
      have h1 := mul_le_mul (mul_le_mul hbq0 hbq1 hnn1 hq0_nn) hbe2 hne2 (mul_nonneg hq0_nn hq1_nn); linarith
    · dsimp only [xFactor]; push_cast [c4]
      have h1 := mul_le_mul (mul_le_mul hbe0 hbe1 hne1 he0_nn) hbq2 hnn2 (mul_nonneg he0_nn he1_nn); linarith
    · dsimp only [xFactor]; push_cast [c5]
      have h1 := mul_le_mul (mul_le_mul hbq0 hbe1 hne1 hq0_nn) hbq2 hnn2 (mul_nonneg hq0_nn he1_nn); linarith
    · dsimp only [xFactor]; push_cast [c6]
      have h1 := mul_le_mul (mul_le_mul hbe0 hbq1 hnn1 he0_nn) hbq2 hnn2 (mul_nonneg he0_nn hq1_nn); linarith
    · dsimp only [xFactor]; push_cast [c7]
      have h1 := mul_le_mul (mul_le_mul hbq0 hbq1 hnn1 hq0_nn) hbq2 hnn2 (mul_nonneg hq0_nn hq1_nn); linarith
  let y : Fin 6 → ℝ := fun j => p ⟨j.val + 3, by omega⟩
  have hy_icc : ∀ j : Fin 6, y j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    fin_cases j
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l3 : ℝ) / 64).trans hp3.1, hp3.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr3)⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l4 : ℝ) / 64).trans hp4.1, hp4.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr4)⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l5 : ℝ) / 64).trans hp5.1, hp5.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr5)⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l6 : ℝ) / 64).trans hp6.1, hp6.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr6)⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l7 : ℝ) / 64).trans hp7.1, hp7.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr7)⟩
    · exact ⟨(by positivity : (0 : ℝ) ≤ (l8 : ℝ) / 64).trans hp8.1, hp8.2.trans (by rw [div_le_one (by norm_num)]; exact_mod_cast hr8)⟩
  let fH0 : (Fin 6 → Bool) → ℕ := maskFun6 H4Bits
  let fT0 : (Fin 6 → Bool) → ℕ := fun u =>
    c0 * maskFun6 (TSBits 0) u + c1 * maskFun6 (TSBits 1) u + c2 * maskFun6 (TSBits 2) u +
    c3 * maskFun6 (TSBits 3) u + c4 * maskFun6 (TSBits 4) u + c5 * maskFun6 (TSBits 5) u +
    c6 * maskFun6 (TSBits 6) u + c7 * maskFun6 (TSBits 7) u
  have hH0_le : ∀ u, fH0 u ≤ 1 := fun u => by unfold fH0 maskFun6; split_ifs <;> omega
  have hT0_le : ∀ u, fT0 u ≤ 8 * (64 * 64 ^ 6) := fun u => by
    have hm (s : Fin 8) : maskFun6 (TSBits s) u ≤ 1 := by unfold maskFun6; split_ifs <;> omega
    have m0 := Nat.mul_le_mul hc0_le (hm 0)
    have m1 := Nat.mul_le_mul hc1_le (hm 1)
    have m2 := Nat.mul_le_mul hc2_le (hm 2)
    have m3 := Nat.mul_le_mul hc3_le (hm 3)
    have m4 := Nat.mul_le_mul hc4_le (hm 4)
    have m5 := Nat.mul_le_mul hc5_le (hm 5)
    have m6 := Nat.mul_le_mul hc6_le (hm 6)
    have m7 := Nat.mul_le_mul hc7_le (hm 7)
    dsimp only [fT0]; omega
  let rf6 (f : (Fin 6 → Bool) → ℕ) :=
    restrictFun 5 l8 r8 (restrictFun 4 l7 r7 (restrictFun 3 l6 r6
      (restrictFun 2 l5 r5 (restrictFun 1 l4 r4 (restrictFun 0 l3 r3 f)))))
  have hR6_le (f : (Fin 6 → Bool) → ℕ) (M : ℕ) (hf : ∀ u, f u ≤ M) : ∀ u, rf6 f u ≤ 64 ^ 6 * M := by
    have h1 := restrictFun_le (k := 0) (hl3.trans hr3) hr3 hf
    have h2 := restrictFun_le (k := 1) (hl4.trans hr4) hr4 h1
    have h3 := restrictFun_le (k := 2) (hl5.trans hr5) hr5 h2
    have h4 := restrictFun_le (k := 3) (hl6.trans hr6) hr6 h3
    have h5 := restrictFun_le (k := 4) (hl7.trans hr7) hr7 h4
    have h6 := restrictFun_le (k := 5) (hl8.trans hr8) hr8 h5
    intro u; exact (h6 u).trans_eq (by ring)
  have hR6_pack (f : (Fin 6 → Bool) → ℕ) (M : ℕ) (hf : ∀ u, f u ≤ M) (hM : 64 ^ 5 * M < B) :
      restrict6 l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8 (pack1 f) = pack1 (rf6 f) := by
    have h0' : ∀ u, f u < B := fun u => lt_of_le_of_lt ((hf u).trans (Nat.le_mul_of_pos_left M (by decide))) hM
    have h1 := restrictFun_le (k := 0) (hl3.trans hr3) hr3 hf
    have h1' : ∀ u, restrictFun 0 l3 r3 f u < B := fun u =>
      lt_of_le_of_lt ((h1 u).trans (Nat.mul_le_mul_right M (by decide : 64 ≤ 64 ^ 5))) hM
    have h2 := restrictFun_le (k := 1) (hl4.trans hr4) hr4 h1
    have h2' : ∀ u, restrictFun 1 l4 r4 (restrictFun 0 l3 r3 f) u < B := fun u =>
      lt_of_le_of_lt ((h2 u).trans (by calc 64 * (64 * M) = 64 ^ 2 * M := by ring
        _ ≤ 64 ^ 5 * M := Nat.mul_le_mul_right M (by decide))) hM
    have h3 := restrictFun_le (k := 2) (hl5.trans hr5) hr5 h2
    have h3' : ∀ u, restrictFun 2 l5 r5 _ u < B := fun u =>
      lt_of_le_of_lt ((h3 u).trans (by calc 64 * (64 * (64 * M)) = 64 ^ 3 * M := by ring
        _ ≤ 64 ^ 5 * M := Nat.mul_le_mul_right M (by decide))) hM
    have h4 := restrictFun_le (k := 3) (hl6.trans hr6) hr6 h3
    have h4' : ∀ u, restrictFun 3 l6 r6 _ u < B := fun u =>
      lt_of_le_of_lt ((h4 u).trans (by calc 64 * (64 * (64 * (64 * M))) = 64 ^ 4 * M := by ring
        _ ≤ 64 ^ 5 * M := Nat.mul_le_mul_right M (by decide))) hM
    have h5 := restrictFun_le (k := 4) (hl7.trans hr7) hr7 h4
    have h5' : ∀ u, restrictFun 4 l7 r7 _ u < B := fun u =>
      lt_of_le_of_lt ((h5 u).trans_eq (by ring)) hM
    unfold restrict6; dsimp only
    change restrict1 (5 : Fin 6).val l8 r8 (restrict1 (4 : Fin 6).val l7 r7
      (restrict1 (3 : Fin 6).val l6 r6 (restrict1 (2 : Fin 6).val l5 r5
        (restrict1 (1 : Fin 6).val l4 r4 (restrict1 (0 : Fin 6).val l3 r3 (pack1 f)))))) = pack1 (rf6 f)
    rw [restrict1_pack1 (k := 0) h0', restrict1_pack1 (k := 1) h1',
        restrict1_pack1 (k := 2) h2', restrict1_pack1 (k := 3) h3',
        restrict1_pack1 (k := 4) h4', restrict1_pack1 (k := 5) h5']
  have hH4P : H4P = pack1 fH0 := packMask6_eq_pack1 H4Bits
  have hT0P : c0 * TS0P + c1 * TS1P + c2 * TS2P + c3 * TS3P +
      c4 * TS4P + c5 * TS5P + c6 * TS6P + c7 * TS7P = pack1 fT0 := by
    unfold TS0P TS1P TS2P TS3P TS4P TS5P TS6P TS7P
    simp only [packMask6_eq_pack1, pack1_mul_left, pack1_add]; rfl
  have hHb : restrict6 l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8 H4P = pack1 (rf6 fH0) := by
    rw [hH4P]; exact hR6_pack fH0 1 hH0_le (by norm_num [B, W])
  have hTb : restrict6 l3 l4 l5 l6 l7 l8 r3 r4 r5 r6 r7 r8
      (c0 * TS0P + c1 * TS1P + c2 * TS2P + c3 * TS3P +
       c4 * TS4P + c5 * TS5P + c6 * TS6P + c7 * TS7P) = pack1 (rf6 fT0) := by
    rw [hT0P]; exact hR6_pack fT0 (8 * (64 * 64 ^ 6)) hT0_le (by norm_num [B, W])
  unfold checkLeaf at hchk
  dsimp only [q0, q1, q2, c0, e0, e1, e2, c1, c2, c3, c4, c5, c6, c7] at hchk
  rw [hHb, hTb, pack1_mul, packVec_mul_left, rhsPlusTop, rhsAll, cweights729_eq, packVec_mul_left] at hchk
  have hLHS_lt : ∀ w < 729, 50000 * conv (rf6 fH0) (rf6 fT0) w < Tguard := fun w _ => by
    have hH := hR6_le fH0 1 hH0_le
    have hT := hR6_le fT0 (8 * (64 * 64 ^ 6)) hT0_le
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 50000 (conv_le hH hT w)) (by decide)
  have hRHS_lt : ∀ w < 729, rhsConst * 2 ^ ones3 w < Tguard := fun w _ => by
    have h1 : ones3 w ≤ 6 := by
      calc ones3 w ≤ ∑ _e : Fin 6, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = 6 := by simp
    exact lt_of_le_of_lt (Nat.mul_le_mul_left rhsConst (Nat.pow_le_pow_right (by decide) h1)) (by decide)
  have hle_all := allLe729_sound hLHS_lt hRHS_lt hchk
  let res (a b : ℕ) (v : ℝ) : ℝ := if a = b then 0 else (v - (a : ℝ) / 64) / (((b : ℝ) - (a : ℝ)) / 64)
  have hres (a b : ℕ) (hab : a ≤ b) (v : ℝ) (hv : v ∈ Set.Icc ((a : ℝ) / 64) ((b : ℝ) / 64)) :
      res a b v ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - res a b v) * ((a : ℝ) / 64) + res a b v * ((b : ℝ) / 64) = v := by
    unfold res
    split_ifs with heq
    · subst heq; constructor
      · exact ⟨le_rfl, zero_le_one⟩
      · have : v = (a : ℝ) / 64 := le_antisymm hv.2 hv.1; linarith
    · have hlt : (a : ℝ) < b := Nat.cast_lt.mpr (lt_of_le_of_ne hab heq)
      have hden : 0 < ((b : ℝ) - (a : ℝ)) / 64 := by linarith
      constructor
      · exact ⟨div_nonneg (by linarith [hv.1]) hden.le, (div_le_one hden).mpr (by linarith [hv.2])⟩
      · have hba : (b : ℝ) - (a : ℝ) ≠ 0 := by linarith
        field_simp [hba]; ring
  let t : Fin 6 → ℝ := ![res l3 r3 (p 3), res l4 r4 (p 4), res l5 r5 (p 5),
                         res l6 r6 (p 6), res l7 r7 (p 7), res l8 r8 (p 8)]
  have ht_icc : ∀ e : Fin 6, t e ∈ Set.Icc (0 : ℝ) 1 := fun e => by
    fin_cases e
    · exact (hres l3 r3 hl3 (p 3) hp3).1
    · exact (hres l4 r4 hl4 (p 4) hp4).1
    · exact (hres l5 r5 hl5 (p 5) hp5).1
    · exact (hres l6 r6 hl6 (p 6) hp6).1
    · exact (hres l7 r7 hl7 (p 7) hp7).1
    · exact (hres l8 r8 hl8 (p 8) hp8).1
  have heval_r6 (f : (Fin 6 → Bool) → ℕ) : eval1 (rf6 f) t = (64 : ℝ) ^ 6 * eval1 f y := by
    dsimp only [rf6]
    rw [eval1_restrictFun 5 (hl8.trans hr8) hr8, eval1_restrictFun 4 (hl7.trans hr7) hr7,
        eval1_restrictFun 3 (hl6.trans hr6) hr6, eval1_restrictFun 2 (hl5.trans hr5) hr5,
        eval1_restrictFun 1 (hl4.trans hr4) hr4, eval1_restrictFun 0 (hl3.trans hr3) hr3]
    simp only [Function.update_of_ne (by decide : (4 : Fin 6) ≠ 5),
               Function.update_of_ne (by decide : (3 : Fin 6) ≠ 5),
               Function.update_of_ne (by decide : (3 : Fin 6) ≠ 4),
               Function.update_of_ne (by decide : (2 : Fin 6) ≠ 5),
               Function.update_of_ne (by decide : (2 : Fin 6) ≠ 4),
               Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
               Function.update_of_ne (by decide : (1 : Fin 6) ≠ 5),
               Function.update_of_ne (by decide : (1 : Fin 6) ≠ 4),
               Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3),
               Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
               Function.update_of_ne (by decide : (0 : Fin 6) ≠ 5),
               Function.update_of_ne (by decide : (0 : Fin 6) ≠ 4),
               Function.update_of_ne (by decide : (0 : Fin 6) ≠ 3),
               Function.update_of_ne (by decide : (0 : Fin 6) ≠ 2),
               Function.update_of_ne (by decide : (0 : Fin 6) ≠ 1)]
    have harg : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update t 5 ((1 - t 5) * ((l8 : ℝ) / 64) + t 5 * ((r8 : ℝ) / 64)))
        4 ((1 - t 4) * ((l7 : ℝ) / 64) + t 4 * ((r7 : ℝ) / 64)))
        3 ((1 - t 3) * ((l6 : ℝ) / 64) + t 3 * ((r6 : ℝ) / 64)))
        2 ((1 - t 2) * ((l5 : ℝ) / 64) + t 2 * ((r5 : ℝ) / 64)))
        1 ((1 - t 1) * ((l4 : ℝ) / 64) + t 1 * ((r4 : ℝ) / 64)))
        0 ((1 - t 0) * ((l3 : ℝ) / 64) + t 0 * ((r3 : ℝ) / 64)) = y := by
      funext e; fin_cases e
      · simpa [t, y] using (hres l3 r3 hl3 (p 3) hp3).2
      · simpa [t, y] using (hres l4 r4 hl4 (p 4) hp4).2
      · simpa [t, y] using (hres l5 r5 hl5 (p 5) hp5).2
      · simpa [t, y] using (hres l6 r6 hl6 (p 6) hp6).2
      · simpa [t, y] using (hres l7 r7 hl7 (p 7) hp7).2
      · simpa [t, y] using (hres l8 r8 hl8 (p 8) hp8).2
    rw [harg]; ring
  have hev := eval2_le_of_le ht_icc hle_all
  rw [eval2_mul_left, eval2_conv, eval2_mul_left, eval2_cweights, mul_one,
      heval_r6 fH0, heval_r6 fT0] at hev
  have heval_nn (f : (Fin 6 → Bool) → ℕ) : 0 ≤ eval1 f y :=
    Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun e _ => by
        have := hy_icc e; cases u e <;> simp [bern1] <;> linarith [this.1, this.2])
  have hT_le : (64 * 64 ^ 6 : ℝ) * (p 0 * p 1 * p 2 * T19258 p) ≤ eval1 fT0 y := by
    unfold T19258
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsum8 : eval1 fT0 y = ∑ s : Fin 8, ((match s with
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
        | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7) : ℝ) * eval1 (maskFun6 (TSBits s)) y := by
      rw [Fin.sum_univ_eight]
      dsimp only [fT0]
      simp only [eval1_add, eval1_mul_left]
    rw [hsum8]
    apply Finset.sum_le_sum; intro s _
    have hs' := mul_le_mul_of_nonneg_right (hS_bound s) (heval_nn (maskFun6 (TSBits s)))
    linarith
  have hprod_le : (64 * 64 ^ 6 : ℝ) * (H19258 p * T19258 p) ≤ eval1 fH0 y * eval1 fT0 y := by
    unfold H19258
    have h1 := mul_le_mul_of_nonneg_left hT_le (heval_nn fH0)
    change _ ≤ eval1 fH0 y * eval1 fT0 y at h1
    linarith
  have hfinal : 50000 * (64 * 64 ^ 18 : ℝ) * (H19258 p * T19258 p) ≤ 967 * (64 * 64 ^ 18 : ℝ) := by
    have hev' : 50000 * (64 : ℝ) ^ 12 * (eval1 fH0 y * eval1 fT0 y) ≤ 967 * (64 * 64 ^ 18 : ℝ) := by
      push_cast [rhsConst] at hev; linarith
    have hmul : 50000 * (64 : ℝ) ^ 12 * ((64 * 64 ^ 6 : ℝ) * (H19258 p * T19258 p)) ≤
        50000 * (64 : ℝ) ^ 12 * (eval1 fH0 y * eval1 fT0 y) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith
  have hscale : (0 : ℝ) < 50000 * (64 * 64 ^ 18) := by positivity
  have hmul2 : H19258 p * T19258 p * (50000 * (64 * 64 ^ 18)) ≤ (967 / 50000) * (50000 * (64 * 64 ^ 18)) := by
    linarith
  exact le_of_mul_le_mul_right hmul2 hscale

private lemma tighten_mem {l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ}
    {p : Fin 9 → ℝ}
    (_hr0 : r0 ≤ 64) (hr1 : r1 ≤ 64) (hr2 : r2 ≤ 64) (_hr3 : r3 ≤ 64) (_hr4 : r4 ≤ 64)
    (_hr5 : r5 ≤ 64) (hr6 : r6 ≤ 64) (hr7 : r7 ≤ 64) (hr8 : r8 ≤ 64)
    (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1) (h28 : p 8 ≤ p 2) (h27 : p 7 ≤ p 2) (h16 : p 6 ≤ p 1)
    (hp0 : p 0 ∈ Set.Icc ((l0 : ℝ) / 64) ((r0 : ℝ) / 64))
    (hp1 : p 1 ∈ Set.Icc ((l1 : ℝ) / 64) ((r1 : ℝ) / 64))
    (hp2 : p 2 ∈ Set.Icc ((l2 : ℝ) / 64) ((r2 : ℝ) / 64))
    (hp3 : p 3 ∈ Set.Icc ((l3 : ℝ) / 64) ((r3 : ℝ) / 64))
    (hp4 : p 4 ∈ Set.Icc ((l4 : ℝ) / 64) ((r4 : ℝ) / 64))
    (hp5 : p 5 ∈ Set.Icc ((l5 : ℝ) / 64) ((r5 : ℝ) / 64))
    (hp6 : p 6 ∈ Set.Icc ((l6 : ℝ) / 64) ((r6 : ℝ) / 64))
    (hp7 : p 7 ∈ Set.Icc ((l7 : ℝ) / 64) ((r7 : ℝ) / 64))
    (hp8 : p 8 ∈ Set.Icc ((l8 : ℝ) / 64) ((r8 : ℝ) / 64)) :
    let l2' := max l2 (max l7 l8)
    let l1' := max l1 (max l2' l6)
    let l0' := max l0 l1'
    let r1' := min r1 r0
    let r2' := min r2 r1'
    let r6' := min r6 r1'
    let r7' := min r7 r2'
    let r8' := min r8 r2'
    (p 0 ∈ Set.Icc ((l0' : ℝ) / 64) ((r0 : ℝ) / 64)) ∧
    (p 1 ∈ Set.Icc ((l1' : ℝ) / 64) ((r1' : ℝ) / 64)) ∧
    (p 2 ∈ Set.Icc ((l2' : ℝ) / 64) ((r2' : ℝ) / 64)) ∧
    (p 6 ∈ Set.Icc ((l6 : ℝ) / 64) ((r6' : ℝ) / 64)) ∧
    (p 7 ∈ Set.Icc ((l7 : ℝ) / 64) ((r7' : ℝ) / 64)) ∧
    (p 8 ∈ Set.Icc ((l8 : ℝ) / 64) ((r8' : ℝ) / 64)) ∧
    (l0' ≤ r0 ∧ l1' ≤ r1' ∧ l2' ≤ r2' ∧ l3 ≤ r3 ∧ l4 ≤ r4 ∧ l5 ≤ r5 ∧ l6 ≤ r6' ∧ l7 ≤ r7' ∧ l8 ≤ r8') ∧
    (r1' ≤ 64 ∧ r2' ≤ 64 ∧ r6' ≤ 64 ∧ r7' ≤ 64 ∧ r8' ≤ 64) := by
  intro l2' l1' l0' r1' r2' r6' r7' r8'
  have hmax (a b : ℕ) (x : ℝ) (ha : (a : ℝ) / 64 ≤ x) (hb : (b : ℝ) / 64 ≤ x) :
      ((max a b : ℕ) : ℝ) / 64 ≤ x := by
    rcases le_total a b with h | h
    · simp [max_eq_right h, hb]
    · simp [max_eq_left h, ha]
  have hmin (a b : ℕ) (x : ℝ) (ha : x ≤ (a : ℝ) / 64) (hb : x ≤ (b : ℝ) / 64) :
      x ≤ ((min a b : ℕ) : ℝ) / 64 := by
    rcases le_total a b with h | h
    · simp [min_eq_left h, ha]
    · simp [min_eq_right h, hb]
  have hp2' : p 2 ∈ Set.Icc ((l2' : ℝ) / 64) ((r2' : ℝ) / 64) :=
    ⟨hmax _ _ _ hp2.1 (hmax _ _ _ (hp7.1.trans h27) (hp8.1.trans h28)),
     hmin _ _ _ hp2.2 (hmin _ _ _ (h12.trans hp1.2) ((h12.trans h01).trans hp0.2))⟩
  have hp1' : p 1 ∈ Set.Icc ((l1' : ℝ) / 64) ((r1' : ℝ) / 64) :=
    ⟨hmax _ _ _ hp1.1 (hmax _ _ _ (hp2'.1.trans h12) (hp6.1.trans h16)),
     hmin _ _ _ hp1.2 (h01.trans hp0.2)⟩
  have hp0' : p 0 ∈ Set.Icc ((l0' : ℝ) / 64) ((r0 : ℝ) / 64) :=
    ⟨hmax _ _ _ hp0.1 (hp1'.1.trans h01), hp0.2⟩
  have hp6' : p 6 ∈ Set.Icc ((l6 : ℝ) / 64) ((r6' : ℝ) / 64) :=
    ⟨hp6.1, hmin _ _ _ hp6.2 (h16.trans hp1'.2)⟩
  have hp7' : p 7 ∈ Set.Icc ((l7 : ℝ) / 64) ((r7' : ℝ) / 64) :=
    ⟨hp7.1, hmin _ _ _ hp7.2 (h27.trans hp2'.2)⟩
  have hp8' : p 8 ∈ Set.Icc ((l8 : ℝ) / 64) ((r8' : ℝ) / 64) :=
    ⟨hp8.1, hmin _ _ _ hp8.2 (h28.trans hp2'.2)⟩
  have hle_of_icc (a b : ℕ) (x : ℝ) (h : x ∈ Set.Icc ((a : ℝ) / 64) ((b : ℝ) / 64)) : a ≤ b := by
    have : (a : ℝ) / 64 ≤ (b : ℝ) / 64 := h.1.trans h.2
    exact_mod_cast (show (a : ℝ) ≤ b by linarith)
  exact ⟨hp0', hp1', hp2', hp6', hp7', hp8',
    ⟨hle_of_icc _ _ _ hp0', hle_of_icc _ _ _ hp1', hle_of_icc _ _ _ hp2',
     hle_of_icc _ _ _ hp3, hle_of_icc _ _ _ hp4, hle_of_icc _ _ _ hp5,
     hle_of_icc _ _ _ hp6', hle_of_icc _ _ _ hp7', hle_of_icc _ _ _ hp8'⟩,
    ⟨(min_le_left _ _).trans hr1, (min_le_left _ _).trans hr2, (min_le_left _ _).trans hr6,
     (min_le_left _ _).trans hr7, (min_le_left _ _).trans hr8⟩⟩

private lemma checkTree_sound (tr : BTree)
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℕ}
    {p : Fin 9 → ℝ}
    (hr0 : r0 ≤ 64) (hr1 : r1 ≤ 64) (hr2 : r2 ≤ 64) (hr3 : r3 ≤ 64) (hr4 : r4 ≤ 64)
    (hr5 : r5 ≤ 64) (hr6 : r6 ≤ 64) (hr7 : r7 ≤ 64) (hr8 : r8 ≤ 64)
    (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1) (h28 : p 8 ≤ p 2) (h27 : p 7 ≤ p 2) (h16 : p 6 ≤ p 1)
    (hp0 : p 0 ∈ Set.Icc ((l0 : ℝ) / 64) ((r0 : ℝ) / 64))
    (hp1 : p 1 ∈ Set.Icc ((l1 : ℝ) / 64) ((r1 : ℝ) / 64))
    (hp2 : p 2 ∈ Set.Icc ((l2 : ℝ) / 64) ((r2 : ℝ) / 64))
    (hp3 : p 3 ∈ Set.Icc ((l3 : ℝ) / 64) ((r3 : ℝ) / 64))
    (hp4 : p 4 ∈ Set.Icc ((l4 : ℝ) / 64) ((r4 : ℝ) / 64))
    (hp5 : p 5 ∈ Set.Icc ((l5 : ℝ) / 64) ((r5 : ℝ) / 64))
    (hp6 : p 6 ∈ Set.Icc ((l6 : ℝ) / 64) ((r6 : ℝ) / 64))
    (hp7 : p 7 ∈ Set.Icc ((l7 : ℝ) / 64) ((r7 : ℝ) / 64))
    (hp8 : p 8 ∈ Set.Icc ((l8 : ℝ) / 64) ((r8 : ℝ) / 64))
    (hchk : checkTree tr l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 = true) :
    H19258 p * T19258 p ≤ 967 / 50000 := by
  induction tr generalizing l0 l1 l2 l3 l4 l5 l6 l7 l8 r0 r1 r2 r3 r4 r5 r6 r7 r8 with
  | prune =>
    obtain ⟨_, _, _, _, _, _, ⟨hl0', hl1', hl2', hl3', hl4', hl5', hl6', hl7', hl8'⟩, _⟩ :=
      tighten_mem hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 h01 h12 h28 h27 h16
        hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    unfold checkTree tightenStep at hchk
    simp only [Nat.not_lt.mpr hl0', Nat.not_lt.mpr hl1', Nat.not_lt.mpr hl2',
               Nat.not_lt.mpr hl3', Nat.not_lt.mpr hl4', Nat.not_lt.mpr hl5',
               Nat.not_lt.mpr hl6', Nat.not_lt.mpr hl7', Nat.not_lt.mpr hl8',
               decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
  | leaf =>
    obtain ⟨hp0', hp1', hp2', hp6', hp7', hp8',
            ⟨hl0', hl1', hl2', hl3', hl4', hl5', hl6', hl7', hl8'⟩,
            ⟨hr1', hr2', hr6', hr7', hr8'⟩⟩ :=
      tighten_mem hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 h01 h12 h28 h27 h16
        hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    unfold checkTree tightenStep at hchk
    simp only [Nat.not_lt.mpr hl0', Nat.not_lt.mpr hl1', Nat.not_lt.mpr hl2',
               Nat.not_lt.mpr hl3', Nat.not_lt.mpr hl4', Nat.not_lt.mpr hl5',
               Nat.not_lt.mpr hl6', Nat.not_lt.mpr hl7', Nat.not_lt.mpr hl8',
               decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
    exact checkLeaf_sound hl0' hl1' hl2' hl3' hl4' hl5' hl6' hl7' hl8'
      hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8'
      hp0' hp1' hp2' hp3 hp4 hp5 hp6' hp7' hp8' hchk
  | split i mid lo hi ihlo ihhi =>
    obtain ⟨hp0', hp1', hp2', hp6', hp7', hp8',
            ⟨hl0', hl1', hl2', hl3', hl4', hl5', hl6', hl7', hl8'⟩,
            ⟨hr1', hr2', hr6', hr7', hr8'⟩⟩ :=
      tighten_mem hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 h01 h12 h28 h27 h16
        hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
    unfold checkTree tightenStep at hchk
    simp only [Nat.not_lt.mpr hl0', Nat.not_lt.mpr hl1', Nat.not_lt.mpr hl2',
               Nat.not_lt.mpr hl3', Nat.not_lt.mpr hl4', Nat.not_lt.mpr hl5',
               Nat.not_lt.mpr hl6', Nat.not_lt.mpr hl7', Nat.not_lt.mpr hl8',
               decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
               Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hmid, hbranch⟩ := hchk
    match i with
    | 0 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 0) ((mid : ℝ) / 64) with h | h
      · exact ihlo hmid hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' ⟨hp0'.1, h⟩ hp1' hp2' hp3 hp4 hp5 hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' ⟨h, hp0'.2⟩ hp1' hp2' hp3 hp4 hp5 hp6' hp7' hp8' hbranch.2
    | 1 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 1) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hmid hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' ⟨hp1'.1, h⟩ hp2' hp3 hp4 hp5 hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' ⟨h, hp1'.2⟩ hp2' hp3 hp4 hp5 hp6' hp7' hp8' hbranch.2
    | 2 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 2) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hmid hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' ⟨hp2'.1, h⟩ hp3 hp4 hp5 hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' ⟨h, hp2'.2⟩ hp3 hp4 hp5 hp6' hp7' hp8' hbranch.2
    | 3 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 3) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hmid hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' ⟨hp3.1, h⟩ hp4 hp5 hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' ⟨h, hp3.2⟩ hp4 hp5 hp6' hp7' hp8' hbranch.2
    | 4 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 4) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hr3 hmid hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 ⟨hp4.1, h⟩ hp5 hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 ⟨h, hp4.2⟩ hp5 hp6' hp7' hp8' hbranch.2
    | 5 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 5) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hr3 hr4 hmid hr6' hr7' hr8' hp0' hp1' hp2' hp3 hp4 ⟨hp5.1, h⟩ hp6' hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 hp4 ⟨h, hp5.2⟩ hp6' hp7' hp8' hbranch.2
    | 6 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 6) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hr3 hr4 hr5 hmid hr7' hr8' hp0' hp1' hp2' hp3 hp4 hp5 ⟨hp6'.1, h⟩ hp7' hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 hp4 hp5 ⟨h, hp6'.2⟩ hp7' hp8' hbranch.2
    | 7 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 7) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hr3 hr4 hr5 hr6' hmid hr8' hp0' hp1' hp2' hp3 hp4 hp5 hp6' ⟨hp7'.1, h⟩ hp8' hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 hp4 hp5 hp6' ⟨h, hp7'.2⟩ hp8' hbranch.2
    | _ + 8 =>
      simp only [Bool.and_eq_true] at hbranch
      rcases le_total (p 8) ((mid : ℝ) / 64) with h | h
      · exact ihlo hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hmid hp0' hp1' hp2' hp3 hp4 hp5 hp6' hp7' ⟨hp8'.1, h⟩ hbranch.1
      · exact ihhi hr0 hr1' hr2' hr3 hr4 hr5 hr6' hr7' hr8' hp0' hp1' hp2' hp3 hp4 hp5 hp6' hp7' ⟨h, hp8'.2⟩ hbranch.2

theorem H19258_mul_T19258_le {p : Fin 9 → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1) (h28 : p 8 ≤ p 2) (h27 : p 7 ≤ p 2) (h16 : p 6 ≤ p 1) :
    H19258 p * T19258 p ≤ 967 / 50000 := by
  have hi (i : Fin 9) : p i ∈ Set.Icc (((0 : ℕ) : ℝ) / 64) (((64 : ℕ) : ℝ) / 64) := by
    simpa using hp i
  exact checkTree_sound certTree le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    h01 h12 h28 h27 h16 (hi 0) (hi 1) (hi 2) (hi 3) (hi 4) (hi 5) (hi 6) (hi 7) (hi 8) certTree_ok

/-! ## 6. Bridge from `Bundles.avg q` on `assemble nine q19258.rows` to `H19258` / `T19258` -/

private def xMatch (s : Fin 8) (x : ℕ) : Bool :=
  match s with
  | 0 => x != 7
  | 1 => (x &&& 1) == 0
  | 2 => (x &&& 2) == 0
  | 3 => (x &&& 3) == 0
  | 4 => (x &&& 4) == 0
  | 5 => (x &&& 5) == 0
  | 6 => (x &&& 6) == 0
  | 7 => (x &&& 7) == 0

private def k3 (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * 0))

private def k4 (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * ((if d then 1 else 0) + 2 * 0)))

private def checkRows (b : Bool) (u v : ℕ) : Bool :=
  let b0 := u.testBit 0; let b1 := u.testBit 1; let b2 := u.testBit 2
  let b3 := v.testBit 0; let b4 := v.testBit 1; let b5 := v.testBit 2
  let b6 := v.testBit 3; let b7 := v.testBit 4; let b8 := v.testBit 5
  ((128 : ℕ).testBit (k3 b0 b1 b2) == b) &&
  ((232 : ℕ).testBit (k3 b3 b4 b5) == b) &&
  ((43136 : ℕ).testBit (k4 b0 b3 b6 b7) == b) &&
  ((43136 : ℕ).testBit (k4 b1 b4 b6 b8) == b) &&
  ((43136 : ℕ).testBit (k4 b2 b5 b7 b8) == b)

private lemma checkRows_H :
    (List.range 8).all (fun u => (List.range 64).all (fun v =>
      checkRows true u v == ((u == 7) && H4Bits.testBit v))) = true := by decide

private lemma checkRows_T :
    (List.range 8).all (fun u => (List.range 64).all (fun v =>
      checkRows false u v == ((List.finRange 8).any fun s => xMatch s u && (TSBits s).testBit v))) = true := by decide

private lemma TS_disjoint :
    (List.range 64).all (fun y =>
      ((List.finRange 8).filter fun s => (TSBits s).testBit y).length ≤ 1) = true := by decide

private def splitX : X ≃ ((Fin 3 → Bool) × (Fin 6 → Bool)) × Bool where
  toFun z := ((fun i => z ⟨i.val, by omega⟩, fun j => z ⟨j.val + 3, by omega⟩), z 9)
  invFun p i :=
    if h3 : i.val < 3 then p.1.1 ⟨i.val, h3⟩
    else if h9 : i.val < 9 then p.1.2 ⟨i.val - 3, by omega⟩
    else p.2
  left_inv z := by
    funext i
    by_cases h3 : i.val < 3
    · simp [h3]
    · by_cases h9 : i.val < 9
      · simp [h3, h9, show i.val - 3 + 3 = i.val by omega]
      · have hi : i = 9 := Fin.ext (by omega)
        subst hi; simp
  right_inv p := by
    rcases p with ⟨⟨u, v⟩, b⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i; simp [i.isLt]
    · funext j; simp [show ¬(j.val + 3 < 3) by omega, show j.val + 3 < 9 by omega]
    · simp

private lemma key3_eq (f : Fin 3 → Bool) : Profile.key f = k3 (f 0) (f 1) (f 2) := by
  simp [Profile.key, k3]

private lemma key4_eq (f : Fin 4 → Bool) : Profile.key f = k4 (f 0) (f 1) (f 2) (f 3) := by
  simp [Profile.key, k4]

private lemma read_q19258_splitX (b : Bool) (u : Fin 3 → Bool) (v : Fin 6 → Bool) (b' : Bool) :
    read (assemble nine q19258.rows b) (splitX.symm ((u, v), b')) =
    checkRows b (Profile.key u) (Profile.key v) := by
  apply Bool.eq_iff_iff.mpr
  rw [assembly]
  have h0 : splitX.symm ((u, v), b') 0 = u 0 := rfl
  have h1 : splitX.symm ((u, v), b') 1 = u 1 := rfl
  have h2 : splitX.symm ((u, v), b') 2 = u 2 := rfl
  have h3 : splitX.symm ((u, v), b') 3 = v 0 := rfl
  have h4 : splitX.symm ((u, v), b') 4 = v 1 := rfl
  have h5 : splitX.symm ((u, v), b') 5 = v 2 := rfl
  have h6 : splitX.symm ((u, v), b') 6 = v 3 := rfl
  have h7 : splitX.symm ((u, v), b') 7 = v 4 := rfl
  have h8 : splitX.symm ((u, v), b') 8 = v 5 := rfl
  have hu0 : (Profile.key u).testBit 0 = u 0 := Profile.key_bit u 0
  have hu1 : (Profile.key u).testBit 1 = u 1 := Profile.key_bit u 1
  have hu2 : (Profile.key u).testBit 2 = u 2 := Profile.key_bit u 2
  have hv0 : (Profile.key v).testBit 0 = v 0 := Profile.key_bit v 0
  have hv1 : (Profile.key v).testBit 1 = v 1 := Profile.key_bit v 1
  have hv2 : (Profile.key v).testBit 2 = v 2 := Profile.key_bit v 2
  have hv3 : (Profile.key v).testBit 3 = v 3 := Profile.key_bit v 3
  have hv4 : (Profile.key v).testBit 4 = v 4 := Profile.key_bit v 4
  have hv5 : (Profile.key v).testBit 5 = v 5 := Profile.key_bit v 5
  have hk0 : Profile.key (splitX.symm ((u, v), b') ∘ nine.pos 0) = k3 (u 0) (u 1) (u 2) := by
    change Profile.key (fun k : Fin 3 => splitX.symm ((u, v), b') (nine.pos 0 k)) = _
    rw [key3_eq]; simp [nine, h0, h1, h2]
  have hk1 : Profile.key (splitX.symm ((u, v), b') ∘ nine.pos 1) = k3 (v 0) (v 1) (v 2) := by
    change Profile.key (fun k : Fin 3 => splitX.symm ((u, v), b') (nine.pos 1 k)) = _
    rw [key3_eq]; simp [nine, h3, h4, h5]
  have hk2 : Profile.key (splitX.symm ((u, v), b') ∘ nine.pos 2) = k4 (u 0) (v 0) (v 3) (v 4) := by
    change Profile.key (fun k : Fin 4 => splitX.symm ((u, v), b') (nine.pos 2 k)) = _
    rw [key4_eq]; simp [nine, h0, h3, h6, h7]
  have hk3 : Profile.key (splitX.symm ((u, v), b') ∘ nine.pos 3) = k4 (u 1) (v 1) (v 3) (v 5) := by
    change Profile.key (fun k : Fin 4 => splitX.symm ((u, v), b') (nine.pos 3 k)) = _
    rw [key4_eq]; simp [nine, h1, h4, h6, h8]
  have hk4 : Profile.key (splitX.symm ((u, v), b') ∘ nine.pos 4) = k4 (u 2) (v 2) (v 4) (v 5) := by
    change Profile.key (fun k : Fin 4 => splitX.symm ((u, v), b') (nine.pos 4 k)) = _
    rw [key4_eq]; simp [nine, h2, h5, h7, h8]
  have hr0 : (if b then (q19258.rows 0).1 else (q19258.rows 0).2) = 128 := by cases b <;> rfl
  have hr1 : (if b then (q19258.rows 1).1 else (q19258.rows 1).2) = 232 := by cases b <;> rfl
  have hr2 : (if b then (q19258.rows 2).1 else (q19258.rows 2).2) = 43136 := by cases b <;> rfl
  have hr3 : (if b then (q19258.rows 3).1 else (q19258.rows 3).2) = 43136 := by cases b <;> rfl
  have hr4 : (if b then (q19258.rows 4).1 else (q19258.rows 4).2) = 43136 := by cases b <;> rfl
  simp only [checkRows, hu0, hu1, hu2, hv0, hv1, hv2, hv3, hv4, hv5, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro hall
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [hr0, hk0] using hall 0
    · simpa [hr1, hk1] using hall 1
    · simpa [hr2, hk2] using hall 2
    · simpa [hr3, hk3] using hall 3
    · simpa [hr4, hk4] using hall 4
  · rintro ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩ i
    fin_cases i
    · simpa [hr0, hk0] using c0
    · simpa [hr1, hk1] using c1
    · simpa [hr2, hk2] using c2
    · simpa [hr3, hk3] using c3
    · simpa [hr4, hk4] using c4

private lemma mass_splitX (q : Bundles.Bias Idx) (u : Fin 3 → Bool) (v : Fin 6 → Bool) (b : Bool) :
    Bundles.mass q (splitX.symm ((u, v), b)) =
    (∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
    (∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)) *
    prob (q 9) b := by
  unfold Bundles.mass
  rw [show (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} by decide,
      show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, splitX, Equiv.coe_fn_symm_mk,
      show (0 : Fin 10).val < 3 by decide, show (1 : Fin 10).val < 3 by decide,
      show (2 : Fin 10).val < 3 by decide, show ¬((3 : Fin 10).val < 3) by decide,
      show ¬((4 : Fin 10).val < 3) by decide, show ¬((5 : Fin 10).val < 3) by decide,
      show ¬((6 : Fin 10).val < 3) by decide, show ¬((7 : Fin 10).val < 3) by decide,
      show ¬((8 : Fin 10).val < 3) by decide, show ¬((9 : Fin 10).val < 3) by decide,
      show (3 : Fin 10).val < 9 by decide, show (4 : Fin 10).val < 9 by decide,
      show (5 : Fin 10).val < 9 by decide, show (6 : Fin 10).val < 9 by decide,
      show (7 : Fin 10).val < 9 by decide, show (8 : Fin 10).val < 9 by decide,
      show ¬((9 : Fin 10).val < 9) by decide, ↓reduceDIte]
  have hpb (a : I) (c : Bool) : prob a c = bern1 c (a : ℝ) := by cases c <;> rfl
  simp only [hpb,
      show (⟨(0 : Fin 10).val, _⟩ : Fin 3) = 0 by rfl,
      show (⟨(1 : Fin 10).val, _⟩ : Fin 3) = 1 by rfl,
      show (⟨(2 : Fin 10).val, _⟩ : Fin 3) = 2 by rfl,
      show (⟨(3 : Fin 10).val - 3, _⟩ : Fin 6) = 0 by rfl,
      show (⟨(4 : Fin 10).val - 3, _⟩ : Fin 6) = 1 by rfl,
      show (⟨(5 : Fin 10).val - 3, _⟩ : Fin 6) = 2 by rfl,
      show (⟨(6 : Fin 10).val - 3, _⟩ : Fin 6) = 3 by rfl,
      show (⟨(7 : Fin 10).val - 3, _⟩ : Fin 6) = 4 by rfl,
      show (⟨(8 : Fin 10).val - 3, _⟩ : Fin 6) = 5 by rfl,
      show (⟨(0 : Fin 3).val, _⟩ : Idx) = 0 by rfl,
      show (⟨(1 : Fin 3).val, _⟩ : Idx) = 1 by rfl,
      show (⟨(2 : Fin 3).val, _⟩ : Idx) = 2 by rfl,
      show (⟨(0 : Fin 6).val + 3, _⟩ : Idx) = 3 by rfl,
      show (⟨(1 : Fin 6).val + 3, _⟩ : Idx) = 4 by rfl,
      show (⟨(2 : Fin 6).val + 3, _⟩ : Idx) = 5 by rfl,
      show (⟨(3 : Fin 6).val + 3, _⟩ : Idx) = 6 by rfl,
      show (⟨(4 : Fin 6).val + 3, _⟩ : Idx) = 7 by rfl,
      show (⟨(5 : Fin 6).val + 3, _⟩ : Idx) = 8 by rfl]
  ring

private lemma avg_H19258_eq (q : Bundles.Bias Idx) :
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows true)) =
    H19258 (fun i => (q i.castSucc : ℝ)) := by
  unfold Bundles.avg
  rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hterm (u : Fin 3 → Bool) (v : Fin 6 → Bool) (b : Bool) :
      (Bundles.ind ∘ read (assemble nine q19258.rows true)) (splitX.symm ((u, v), b)) =
      (if Profile.key u = 7 then (1 : ℝ) else 0) * (maskFun6 H4Bits v : ℝ) := by
    simp only [Function.comp_apply, read_q19258_splitX, Bundles.ind]
    have hbit := List.all_eq_true.mp (List.all_eq_true.mp checkRows_H _ (List.mem_range.mpr (Profile.key_lt u)))
      _ (List.mem_range.mpr (Profile.key_lt v))
    rw [beq_iff_eq] at hbit
    rw [hbit]
    unfold maskFun6
    by_cases h7 : Profile.key u = 7 <;> cases H4Bits.testBit (Profile.key v) <;> simp [h7]
  simp_rw [mass_splitX, hterm]
  have hsumB (c : ℝ) : ∑ b : Bool, c * prob (q 9) b = c := by
    rw [Fintype.sum_bool]; simp [prob]; ring
  have hinner (u : Fin 3 → Bool) (v : Fin 6 → Bool) :
      ∑ b : Bool, (∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
        (∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)) * prob (q 9) b *
        ((if Profile.key u = 7 then (1 : ℝ) else 0) * (maskFun6 H4Bits v : ℝ)) =
      ((if Profile.key u = 7 then (1 : ℝ) else 0) * ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
        ((maskFun6 H4Bits v : ℝ) * ∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)) := by
    calc _ = ∑ b : Bool, (((if Profile.key u = 7 then (1 : ℝ) else 0) * ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
              ((maskFun6 H4Bits v : ℝ) * ∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ))) * prob (q 9) b := by
            apply Finset.sum_congr rfl; intro b _; ring
      _ = _ := hsumB _
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumU : ∑ u : Fin 3 → Bool, (if Profile.key u = 7 then (1 : ℝ) else 0) *
      ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ) =
      (q 0 : ℝ) * (q 1 : ℝ) * (q 2 : ℝ) := by
    rw [Finset.sum_eq_single (fun _ : Fin 3 => true)]
    · have hk7 : Profile.key (fun _ : Fin 3 => true) = 7 := by decide
      rw [if_pos hk7, one_mul, Fin.prod_univ_three]; simp [bern1]
    · intro u _ hne
      have hne7 : Profile.key u ≠ 7 := by
        intro h7; apply hne; funext i
        have := Profile.key_bit u i; rw [h7] at this
        fin_cases i <;> exact this.symm
      simp [hne7]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsumU]
  rfl

private lemma avg_T19258_eq (q : Bundles.Bias Idx) :
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows false)) =
    T19258 (fun i => (q i.castSucc : ℝ)) := by
  unfold Bundles.avg
  rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hterm (u : Fin 3 → Bool) (v : Fin 6 → Bool) (b : Bool) :
      (Bundles.ind ∘ read (assemble nine q19258.rows false)) (splitX.symm ((u, v), b)) =
      ∑ s : Fin 8, (if xMatch s (Profile.key u) then (1 : ℝ) else 0) * (maskFun6 (TSBits s) v : ℝ) := by
    simp only [Function.comp_apply, read_q19258_splitX, Bundles.ind]
    have hv_lt : Profile.key v < 64 := Profile.key_lt v
    have hbit := List.all_eq_true.mp (List.all_eq_true.mp checkRows_T _ (List.mem_range.mpr (Profile.key_lt u)))
      _ (List.mem_range.mpr hv_lt)
    rw [beq_iff_eq] at hbit
    rw [hbit]
    have hdisj := List.all_eq_true.mp TS_disjoint (Profile.key v) (List.mem_range.mpr hv_lt)
    rw [decide_eq_true_eq] at hdisj
    have huniq : ∀ s1 s2 : Fin 8, (TSBits s1).testBit (Profile.key v) = true →
        (TSBits s2).testBit (Profile.key v) = true → s1 = s2 := by
      intro s1 s2 h1 h2
      by_contra hne
      have hm1 : s1 ∈ (List.finRange 8).filter (fun s => (TSBits s).testBit (Profile.key v)) :=
        List.mem_filter.mpr ⟨List.mem_finRange s1, h1⟩
      have hm2 : s2 ∈ (List.finRange 8).filter (fun s => (TSBits s).testBit (Profile.key v)) :=
        List.mem_filter.mpr ⟨List.mem_finRange s2, h2⟩
      cases hl : (List.finRange 8).filter (fun s => (TSBits s).testBit (Profile.key v)) with
      | nil => rw [hl] at hm1; cases hm1
      | cons a tl =>
        rw [hl] at hdisj hm1 hm2
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hdisj; omega)
        subst htl; simp at hm1 hm2; exact hne (hm1.trans hm2.symm)
    by_cases hex : ∃ s0 : Fin 8, (TSBits s0).testBit (Profile.key v) = true
    · obtain ⟨s0, hs0⟩ := hex
      rw [Finset.sum_eq_single s0]
      · have hany : ((List.finRange 8).any fun s => xMatch s (Profile.key u) && (TSBits s).testBit (Profile.key v)) =
            xMatch s0 (Profile.key u) := by
          cases hx : xMatch s0 (Profile.key u)
          · apply List.any_eq_false.mpr; intro s _
            by_cases hse : s = s0
            · subst hse; simp [hx]
            · have hsf : (TSBits s).testBit (Profile.key v) = false := by
                cases hc : (TSBits s).testBit (Profile.key v); rfl; exact (hse (huniq s s0 hc hs0)).elim
              simp [hsf]
          · exact List.any_eq_true.mpr ⟨s0, List.mem_finRange s0, by simp [hx, hs0]⟩
        rw [hany]; unfold maskFun6; rw [if_pos hs0]; cases xMatch s0 (Profile.key u) <;> simp
      · intro s _ hne
        have hsf : (TSBits s).testBit (Profile.key v) = false := by
          cases hc : (TSBits s).testBit (Profile.key v); rfl; exact (hne (huniq s s0 hc hs0)).elim
        unfold maskFun6; simp [hsf]
      · intro h; exact (h (Finset.mem_univ s0)).elim
    · push Not at hex
      have hsf (s : Fin 8) : (TSBits s).testBit (Profile.key v) = false :=
        Bool.eq_false_iff.mpr (hex s)
      have hany : ((List.finRange 8).any fun s => xMatch s (Profile.key u) && (TSBits s).testBit (Profile.key v)) = false :=
        List.any_eq_false.mpr fun s _ => by simp [hsf s]
      rw [hany, if_neg (by decide), Finset.sum_eq_zero]
      intro s _; unfold maskFun6; simp [hsf s]
  simp_rw [mass_splitX, hterm]
  have hsumB (c : ℝ) : ∑ b : Bool, c * prob (q 9) b = c := by
    rw [Fintype.sum_bool]; simp [prob]; ring
  have hinner (u : Fin 3 → Bool) (v : Fin 6 → Bool) :
      ∑ b : Bool, (∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
        (∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)) * prob (q 9) b *
        (∑ s : Fin 8, (if xMatch s (Profile.key u) then (1 : ℝ) else 0) * (maskFun6 (TSBits s) v : ℝ)) =
      ∑ s : Fin 8, ((if xMatch s (Profile.key u) then (1 : ℝ) else 0) *
          ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
        ((maskFun6 (TSBits s) v : ℝ) * ∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)) := by
    calc _ = ∑ b : Bool, ((∑ s : Fin 8, ((if xMatch s (Profile.key u) then (1 : ℝ) else 0) *
                ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ)) *
              ((maskFun6 (TSBits s) v : ℝ) * ∏ j : Fin 6, bern1 (v j) (q ⟨j.val + 3, by omega⟩ : ℝ)))) * prob (q 9) b := by
            apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _; ring
      _ = _ := hsumB _
  simp_rw [hinner]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold T19258 eval1
  apply Finset.sum_congr rfl; intro s _
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  have hsum3 (s : Fin 8) :
      ∑ u : Fin 3 → Bool, (if xMatch s (Profile.key u) then (1 : ℝ) else 0) *
        ∏ i : Fin 3, bern1 (u i) (q ⟨i.val, by omega⟩ : ℝ) =
      xFactor s (q 0 : ℝ) (q 1 : ℝ) (q 2 : ℝ) := by
    let e3 : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨a, b, c⟩ => ![a, b, c]
        invFun := fun u => (u 0, u 1, u 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun u => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e3]; simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e3, Equiv.coe_fn_mk, Fin.prod_univ_three]
    fin_cases s <;> (simp [xMatch, xFactor, bern1, Profile.key]; try ring)
  exact hsum3 s

theorem q19258_sorted_prod (q : Bundles.Bias Idx)
    (h01 : (q 1 : ℝ) ≤ q 0) (h12 : (q 2 : ℝ) ≤ q 1)
    (h28 : (q 8 : ℝ) ≤ q 2) (h27 : (q 7 : ℝ) ≤ q 2) (h16 : (q 6 : ℝ) ≤ q 1) :
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows true)) *
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows false)) ≤ 967 / 50000 := by
  rw [avg_H19258_eq, avg_T19258_eq]
  exact H19258_mul_T19258_le (fun i => (q i.castSucc).property) h01 h12 h28 h27 h16

end Theory
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks.Q19258SWAR
