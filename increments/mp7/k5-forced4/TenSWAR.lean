import TenSWARML
import OrbitPay

/-! # Full 10D Hybrid SWAR Verifier for `K₅` Forced-Edge Exceptions

Combines:
1. Decidable coordinate-permutation symmetry verification (`checkSymPerm`, `sym_swap_le`,
   `sym_s3_sort`, `sym_s4_sort`, `sym_d5_min`).
2. Decidable 4D `K₃ + K₂` boundary face verification (`K3K2Face`, `checkFace_sound`).
3. 5-chunk exact `mulVFloor` + telescopic boundary tangent (`tanCheckStep`, `tanLoop`,
   `leafTanCheck`, `leafTan_sound`).
4. Full dyadic box-tree verifier (`SWARTree`, `checkChild`, `checkTree`, `checkSWAR`,
   `swar_bound`, `swar_impossible`) connecting `DenseFive.pay` and `TenSparse9.order9_sound`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR
open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple read assemble)
open DenseFive (Pattern decoded)
open TenSparse9 (Ord9Step checkOrd9 order9_sound)
open TenSWARBase (vLoR vHiR vLoR_pos vLoR_lt_w w_lt_vHiR k3_k2_face_nonneg k3_k2_face_dual_nonneg
  bern2_sub_zero bern2_sub_one affine_nonneg_of_endpoints)
open TenSWARCore
open TenSWARML

/-! ## 1. Precomputed Masks & `mulVFloor` -/

def ALL_LO24 : ℕ := buildAll ((1 <<< 24) - 1)
def ALL_LO20 : ℕ := buildAll ((1 <<< 20) - 1)
def ALL_LO16 : ℕ := buildAll ((1 <<< 16) - 1)
def ALL_LO12 : ℕ := buildAll ((1 <<< 12) - 1)
def ALL_LO8  : ℕ := buildAll ((1 <<< 8) - 1)
def ALL_BIAS : ℕ := buildAll BIAS

def AX_BIAS0_0 : ℕ := buildDig0 0 BIAS
def AX_BIAS0_1 : ℕ := buildDig0 1 BIAS
def AX_BIAS0_2 : ℕ := buildDig0 2 BIAS
def AX_BIAS0_3 : ℕ := buildDig0 3 BIAS
def AX_BIAS0_4 : ℕ := buildDig0 4 BIAS
def AX_BIAS0_5 : ℕ := buildDig0 5 BIAS
def AX_BIAS0_6 : ℕ := buildDig0 6 BIAS
def AX_BIAS0_7 : ℕ := buildDig0 7 BIAS
def AX_BIAS0_8 : ℕ := buildDig0 8 BIAS
def AX_BIAS0_9 : ℕ := buildDig0 9 BIAS

def getBias0 : ℕ → ℕ
  | 0 => AX_BIAS0_0 | 1 => AX_BIAS0_1 | 2 => AX_BIAS0_2 | 3 => AX_BIAS0_3 | 4 => AX_BIAS0_4
  | 5 => AX_BIAS0_5 | 6 => AX_BIAS0_6 | 7 => AX_BIAS0_7 | 8 => AX_BIAS0_8 | _ => AX_BIAS0_9

lemma getBias0_eq (k : Idx) : getBias0 k.val = buildDig0 k.val BIAS := by
  fin_cases k <;> rfl

def mulVFloor (v4 S3 : ℕ) : ℕ :=
  17 * ((S3 >>> 8) &&& ALL_LO24) +
  12 * ((S3 >>> 12) &&& ALL_LO20) +
  13 * ((S3 >>> 16) &&& ALL_LO16) +
  15 * ((S3 >>> 20) &&& ALL_LO12) +
  v4 * ((S3 >>> 24) &&& ALL_LO8)

/-! ## 2. Decidable Coordinate-Permutation Symmetry Checker -/

def permBitsAux (σ : Fin 10 → Fin 10) (z : ℕ) : List (Fin 10) → ℕ → ℕ
  | [], acc => acc
  | k :: ks, acc =>
    let acc' := if z.testBit (σ k).val then acc ||| (1 <<< k.val) else acc
    permBitsAux σ z ks acc'

def permBits (σ : Fin 10 → Fin 10) (z : ℕ) : ℕ :=
  permBitsAux σ z (List.finRange 10) 0

def isInj10 (σ : Fin 10 → Fin 10) : Bool :=
  (List.finRange 10).all fun k₁ => (List.finRange 10).all fun k₂ =>
    !(σ k₁ == σ k₂) || (k₁ == k₂)

def checkSymPerm (H T : ℕ) (σ : Fin 10 → Fin 10) : Bool :=
  isInj10 σ && (List.range 1024).all fun z =>
    let z' := permBits σ z
    (H.testBit z' == H.testBit z) && (T.testBit z' == T.testBit z)

def swapPerm (a b : Idx) : Fin 10 → Fin 10 :=
  fun k => if k = a then b else if k = b then a else k

/-! ## 3. Decidable 4D `K₃ + K₂` Boundary Face Checker -/

structure K3K2Face where
  bnd  : List (Idx × Bool)
  p1   : Idx
  p2   : Idx
  p3   : Idx
  q    : Idx
  dual : Bool

def faceMatchesBnd (bnd : List (Idx × Bool)) (z : ℕ) : Bool :=
  bnd.all fun p => z.testBit p.1.val == p.2

def checkFace (H T : ℕ) (f : K3K2Face) : Bool :=
  let axes := f.bnd.map Prod.fst ++ [f.p1, f.p2, f.p3, f.q]
  (f.bnd.length == 6) &&
  (axes.foldl (fun acc e => acc ||| (1 <<< e.val)) 0 == 1023) &&
  (List.range 1024).all fun z =>
    if !faceMatchesBnd f.bnd z then true
    else
      let b1 := z.testBit f.p1.val
      let b2 := z.testBit f.p2.val
      let b3 := z.testBit f.p3.val
      let bq := z.testBit f.q.val
      let cnt := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
      if !f.dual then
        (H.testBit z == (b1 && b2 && b3 && bq)) &&
        (T.testBit z == (!bq && (cnt ≤ 1)))
      else
        (T.testBit z == (!b1 && !b2 && !b3 && !bq)) &&
        (H.testBit z == (bq && (cnt ≥ 2)))

/-! ## 4. Telescopic Boundary Tangent & Dyadic SWAR Tree Verifier -/

def boxOnFace (B : DBox) (bnd : List (Idx × Bool)) : Bool :=
  bnd.all fun p =>
    if p.2 then (B p.1).1 + 1 == (1 <<< (B p.1).2)
    else (B p.1).1 == 0

def tanCheckStep (B : ℕ) (er : Idx) (bv : Bool) (err sosMask : ℕ) : Bool × ℕ :=
  let ax := getAx er.val
  let b0 := B &&& ax.m0
  let b1 := (B &&& ax.m1) >>> ax.s
  let b2 := (B &&& ax.m2) >>> (2 * ax.s)
  let bias0 := getBias0 er.val
  let err0 := err * ax.one0
  let q0 := if bv then (bias0 + b1) - (b2 + err0) else (bias0 + b1) - (b0 + err0)
  let q1 := if bv then (bias0 + b0) - (b2 + err0) else (bias0 + b2) - (b0 + err0)
  let D := q0 + (bias0 <<< ax.s) + (q1 <<< (2 * ax.s))
  let D' := sosApply20 sosMask D
  let ok := (D' &&& ALL_TOP4) == ALL_BIT28
  let face := if bv then b2 else b0
  let B' := face + (face <<< ax.s) + (face <<< (2 * ax.s))
  (ok, B')

def tanLoop (err : ℕ) : List (Idx × Bool) → List ℕ → ℕ → Bool
  | [], [], _ => true
  | (er, bv) :: rest, sm :: sms, B =>
    let (ok, B') := tanCheckStep B er bv err sm
    ok && tanLoop err rest sms B'
  | _, _, _ => false

def leafTanCheck (B : DBox) (depth P Hml Tml : ℕ) (f : K3K2Face) (masks : List ℕ) : Bool :=
  let err := depth + depth / 7 + 66
  let n := f.bnd.length
  if !boxOnFace B f.bnd || err ≥ (1 <<< 25) || masks.length != 2 * n then false
  else
    let S3 := lift3 (Hml + Tml)
    let revBnd := f.bnd.reverse
    let B5 := (ALL_BIAS + mulVFloor 5 S3) - P
    let B7 := (ALL_BIAS + mulVFloor 7 S3) - P
    tanLoop err revBnd (masks.take n) B5 &&
    tanLoop err revBnd (masks.drop n) B7

inductive SWARTree where
  | pruneOrd (u l : Idx)
  | leafLin (uNum : ℕ)
  | leafHT (mode : Fin 6) (swap : Bool) (sosMask : ℕ)
  | leafTan (faceIdx : ℕ) (masks : List ℕ)
  | split (k : Idx) (left right : SWARTree)

def hasOrd (ords : List (Idx × Idx)) (u l : Idx) : Bool :=
  ords.any fun p => (p.1 == u) && (p.2 == l)

def checkTree (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) : SWARTree → Bool
  | .pruneOrd u l => hasOrd ords u l && ordDead B u l
  | .leafLin uNum => leafLinCheck Hml Tml uNum
  | .leafHT m swap sm => leafHTCheck P Hml Tml m swap sm
  | .leafTan fi masks =>
    match faces[fi]? with
    | none => false
    | some f => leafTanCheck B depth P Hml Tml f masks
  | .split k left right =>
    let okL := match left with
      | .pruneOrd u l => hasOrd ords u l && ordDead (boxHalf B k false) u l
      | .leafLin uNum =>
        leafLinCheck (splitML (getAx2 k.val) false Hml) (splitML (getAx2 k.val) false Tml) uNum
      | t =>
        checkTree ords faces (boxHalf B k false) (depth + 1)
          (splitHalf (getAx k.val) false P)
          (splitML (getAx2 k.val) false Hml)
          (splitML (getAx2 k.val) false Tml) t
    let okR := match right with
      | .pruneOrd u l => hasOrd ords u l && ordDead (boxHalf B k true) u l
      | .leafLin uNum =>
        leafLinCheck (splitML (getAx2 k.val) true Hml) (splitML (getAx2 k.val) true Tml) uNum
      | t =>
        checkTree ords faces (boxHalf B k true) (depth + 1)
          (splitHalf (getAx k.val) true P)
          (splitML (getAx2 k.val) true Hml)
          (splitML (getAx2 k.val) true Tml) t
    okL && okR

def checkChild (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) (k : Idx) (right : Bool) : SWARTree → Bool
  | .pruneOrd u l => hasOrd ords u l && ordDead (boxHalf B k right) u l
  | .leafLin uNum =>
    leafLinCheck (splitML (getAx2 k.val) right Hml) (splitML (getAx2 k.val) right Tml) uNum
  | t =>
    checkTree ords faces (boxHalf B k right) (depth + 1)
      (splitHalf (getAx k.val) right P)
      (splitML (getAx2 k.val) right Hml)
      (splitML (getAx2 k.val) right Tml) t

def checkSWAR (H T : ℕ) (ords : List (Idx × Idx)) (faces : List K3K2Face) (tr : SWARTree) : Bool :=
  checkTree ords faces rootBox 0 (mulMask 10 H T) (initML H) (initML T) tr

lemma checkTree_split_of_children {ords faces B depth P Hml Tml k left right}
    (hL : checkChild ords faces B depth P Hml Tml k false left = true)
    (hR : checkChild ords faces B depth P Hml Tml k true right = true) :
    checkTree ords faces B depth P Hml Tml (.split k left right) = true := by
  have heq : checkTree ords faces B depth P Hml Tml (.split k left right) =
      (checkChild ords faces B depth P Hml Tml k false left &&
       checkChild ords faces B depth P Hml Tml k true right) := by
    cases left <;> cases right <;> rfl
  rw [heq, hL, hR]; rfl

lemma checkChild_split {ords faces B depth P Hml Tml k right k' l' r'}
    (h : checkTree ords faces (boxHalf B k right) (depth + 1)
           (splitHalf (getAx k.val) right P)
           (splitML (getAx2 k.val) right Hml)
           (splitML (getAx2 k.val) right Tml) (.split k' l' r') = true) :
    checkChild ords faces B depth P Hml Tml k right (.split k' l' r') = true := h


/-! ### 4.1 Zero-Leak Tree Decomposition (`SWARCut` + Path Walkers) -/

def walkB (B : DBox) : List (Idx × Bool) → DBox
  | [] => B
  | (k, d) :: rest => walkB (boxHalf B k d) rest

def walkP (P : ℕ) : List (Idx × Bool) → ℕ
  | [] => P
  | (k, d) :: rest => walkP (splitHalf (getAx k.val) d P) rest

def walkML (M : ℕ) : List (Idx × Bool) → ℕ
  | [] => M
  | (k, d) :: rest => walkML (splitML (getAx2 k.val) d M) rest

inductive SWARCut where
  | done (t : SWARTree)
  | hole (t : SWARTree)
  | split (k : Idx) (left right : SWARCut)

def SWARCut.toTree : SWARCut → SWARTree
  | .done t => t
  | .hole t => t
  | .split k l r => .split k l.toTree r.toTree

def SWARCut.hasDone : SWARCut → Bool
  | .done _ => true
  | .hole _ => false
  | .split _ l r => l.hasDone || r.hasDone

def checkCutChild (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) (k : Idx) (right : Bool) : SWARCut → Bool
  | .done t => checkChild ords faces B depth P Hml Tml k right t
  | .hole _ => true
  | .split k' l' r' =>
    if !(l'.hasDone || r'.hasDone) then true
    else
      let B' := boxHalf B k right
      let P' := splitHalf (getAx k.val) right P
      let H' := splitML (getAx2 k.val) right Hml
      let T' := splitML (getAx2 k.val) right Tml
      checkCutChild ords faces B' (depth + 1) P' H' T' k' false l' &&
      checkCutChild ords faces B' (depth + 1) P' H' T' k' true r'

def checkCutNonHoles (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) : SWARCut → Bool
  | .done t => checkTree ords faces B depth P Hml Tml t
  | .hole _ => true
  | .split k l r =>
    checkCutChild ords faces B depth P Hml Tml k false l &&
    checkCutChild ords faces B depth P Hml Tml k true r

def checkCutChildHoles (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) (k : Idx) (right : Bool) : SWARCut → Prop
  | .done _ => True
  | .hole t => checkChild ords faces B depth P Hml Tml k right t = true
  | .split k' l' r' =>
    let B' := boxHalf B k right
    let P' := splitHalf (getAx k.val) right P
    let H' := splitML (getAx2 k.val) right Hml
    let T' := splitML (getAx2 k.val) right Tml
    checkCutChildHoles ords faces B' (depth + 1) P' H' T' k' false l' ∧
    checkCutChildHoles ords faces B' (depth + 1) P' H' T' k' true r'

def checkCutHoles (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (B : DBox) (depth P Hml Tml : ℕ) : SWARCut → Prop
  | .done _ => True
  | .hole t => checkTree ords faces B depth P Hml Tml t = true
  | .split k l r =>
    checkCutChildHoles ords faces B depth P Hml Tml k false l ∧
    checkCutChildHoles ords faces B depth P Hml Tml k true r

private lemma checkCutChild_of_not_hasDone {ords faces B depth P Hml Tml k right}
    (c : SWARCut) (hd : c.hasDone = false)
    (hh : checkCutChildHoles ords faces B depth P Hml Tml k right c) :
    checkChild ords faces B depth P Hml Tml k right c.toTree = true := by
  induction c generalizing B depth P Hml Tml k right with
  | done _ => simp [SWARCut.hasDone] at hd
  | hole t => exact hh
  | split k' l' r' ihl ihr =>
    simp only [SWARCut.hasDone, Bool.or_eq_false_iff] at hd
    simp only [SWARCut.toTree]
    exact checkChild_split (checkTree_split_of_children
      (ihl hd.1 hh.1) (ihr hd.2 hh.2))

private lemma checkCutChild_sound {ords faces B depth P Hml Tml k right} (c : SWARCut)
    (hn : checkCutChild ords faces B depth P Hml Tml k right c = true)
    (hh : checkCutChildHoles ords faces B depth P Hml Tml k right c) :
    checkChild ords faces B depth P Hml Tml k right c.toTree = true := by
  induction c generalizing B depth P Hml Tml k right with
  | done t => exact hn
  | hole t => exact hh
  | split k' l' r' ihl ihr =>
    simp only [SWARCut.toTree]
    by_cases hdo : (l'.hasDone || r'.hasDone) = true
    · simp only [checkCutChild, hdo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hn
      exact checkChild_split (checkTree_split_of_children
        (ihl hn.1 hh.1) (ihr hn.2 hh.2))
    · have hfalse : (l'.hasDone || r'.hasDone) = false := by
        cases h : (l'.hasDone || r'.hasDone) <;> simp_all
      exact checkCutChild_of_not_hasDone (.split k' l' r') hfalse hh

theorem checkTree_of_cut {ords faces B depth P Hml Tml} (c : SWARCut)
    (hn : checkCutNonHoles ords faces B depth P Hml Tml c = true)
    (hh : checkCutHoles ords faces B depth P Hml Tml c) :
    checkTree ords faces B depth P Hml Tml c.toTree = true := by
  cases c with
  | done t => exact hn
  | hole t => exact hh
  | split k l r =>
    simp only [checkCutNonHoles, Bool.and_eq_true] at hn
    simp only [SWARCut.toTree]
    exact checkTree_split_of_children
      (checkCutChild_sound l hn.1 hh.1)
      (checkCutChild_sound r hn.2 hh.2)

theorem checkSWAR_of_cut {H T : ℕ} {ords faces} (c : SWARCut)
    (hn : checkCutNonHoles ords faces rootBox 0 (mulMask 10 H T) (initML H) (initML T) c = true)
    (hh : checkCutHoles ords faces rootBox 0 (mulMask 10 H T) (initML H) (initML T) c) :
    checkSWAR H T ords faces c.toTree = true :=
  checkTree_of_cut c hn hh

/-! ## 5. Soundness Proofs -/

noncomputable section

/-! ### 5.1 Symmetry Soundness -/

private lemma testBit_or_bit (b : Bool) (e acc k : ℕ) :
    (if b then acc ||| (1 <<< e) else acc).testBit k = (acc.testBit k || (b && (k == e))) := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.true_and]
    by_cases hk : k = e
    · subst hk; simp
    · have hne : (k == e) = false := beq_false_of_ne hk
      rw [hne, Bool.or_false]
      by_cases hle : e ≤ k
      · have hsub : k - e ≠ 0 := by omega
        simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero, hsub]
      · simp [hle]

private lemma testBit_permBitsAux (σ : Fin 10 → Fin 10) (z : ℕ) :
    ∀ (ks : List (Fin 10)) (acc b : ℕ),
      (permBitsAux σ z ks acc).testBit b =
        (acc.testBit b || ks.any fun k => z.testBit (σ k).val && (b == k.val))
  | [], acc, b => by simp [permBitsAux]
  | k :: ks, acc, b => by
    simp only [permBitsAux, testBit_permBitsAux, testBit_or_bit, List.any_cons, Bool.or_assoc]

private lemma testBit_permBits (σ : Fin 10 → Fin 10) (z b : ℕ) :
    (permBits σ z).testBit b = if h : b < 10 then z.testBit (σ ⟨b, h⟩).val else false := by
  unfold permBits
  rw [testBit_permBitsAux, Nat.zero_testBit, Bool.false_or]
  by_cases h : b < 10
  · rw [dif_pos h]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have hkeq : k = ⟨b, h⟩ := Fin.ext hk.2.symm
      rw [← hkeq]; exact hk.1
    · intro hz
      exact ⟨⟨b, h⟩, List.mem_finRange _, by simp [hz]⟩
  · rw [dif_neg h]
    apply Bool.eq_false_iff.mpr
    intro htrue
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp htrue
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    omega

private lemma permBits_lt (σ : Fin 10 → Fin 10) (z : ℕ) : permBits σ z < 1024 := by
  change permBits σ z < 2 ^ 10
  by_contra hge; push Not at hge
  -- Any n ≥ 2^10 has a set bit at some b ≥ 10
  have hpos : 0 < permBits σ z / 2 ^ 10 := Nat.div_pos hge (by decide)
  have hne : permBits σ z / 2 ^ 10 ≠ 0 := hpos.ne'
  obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero hne
  have htb : (permBits σ z).testBit (m + 10) = true := by
    rw [← Nat.testBit_div_two_pow]; exact hm
  rw [testBit_permBits, dif_neg (by omega)] at htb
  cases htb

private lemma isInj10_sound {σ : Fin 10 → Fin 10} (h : isInj10 σ = true) :
    Function.Bijective σ := by
  apply Finite.injective_iff_bijective.mp
  intro k₁ k₂ heq
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h k₁ (List.mem_finRange k₁)) k₂ (List.mem_finRange k₂)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h'
  exact h'.resolve_left (not_not.mpr heq)

private lemma permBits_inj {σ : Fin 10 → Fin 10} (hbij : Function.Bijective σ)
    {z₁ z₂ : ℕ} (h1 : z₁ < 1024) (h2 : z₂ < 1024)
    (heq : permBits σ z₁ = permBits σ z₂) : z₁ = z₂ := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 10
  · obtain ⟨k, hk⟩ := hbij.2 ⟨b, hb⟩
    have hbit := congrArg (fun n => n.testBit k.val) heq
    rw [testBit_permBits, testBit_permBits, dif_pos k.isLt, dif_pos k.isLt] at hbit
    have hfin : (⟨k.val, k.isLt⟩ : Fin 10) = k := rfl
    rw [hfin, hk] at hbit
    exact hbit
  · have hlt1 : z₁ < 2 ^ b := lt_of_lt_of_le (show z₁ < 2 ^ 10 from h1) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : z₂ < 2 ^ b := lt_of_lt_of_le (show z₂ < 2 ^ 10 from h2) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem checkSymPerm_sound {H T : ℕ} {σ : Fin 10 → Fin 10}
    (hchk : checkSymPerm H T σ = true) (q : Idx → I) :
    Bundles.avg (q ∘ σ) (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
    Bundles.avg (q ∘ σ) (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) := by
  simp only [checkSymPerm, Bool.and_eq_true, List.all_eq_true] at hchk
  have hbij := isInj10_sound hchk.1
  let eσ : Equiv.Perm (Fin 10) := Equiv.ofBijective σ hbij
  have havg : ∀ M : ℕ, (∀ z < 1024, M.testBit (permBits σ z) = M.testBit z) →
      Bundles.avg (q ∘ σ) (Bundles.ind ∘ read M) = Bundles.avg q (Bundles.ind ∘ read M) := by
    intro M hM
    rw [← maskAvg_eq_avg M (q ∘ σ), ← maskAvg_eq_avg M q]
    unfold maskAvg
    symm
    have hbijF : Set.BijOn (permBits σ) (↑(Finset.range (2 ^ 10))) (↑(Finset.range (2 ^ 10))) := by
      refine ⟨fun z hz => Finset.mem_coe.mpr (Finset.mem_range.mpr (permBits_lt σ z)),
        fun z₁ hz₁ z₂ hz₂ heq =>
          permBits_inj hbij (Finset.mem_range.mp (Finset.mem_coe.mp hz₁))
            (Finset.mem_range.mp (Finset.mem_coe.mp hz₂)) heq, ?_⟩
      exact (Finset.surjOn_of_injOn_of_card_le (f := permBits σ)
        (fun z _ => Finset.mem_range.mpr (permBits_lt σ z))
        (fun z₁ hz₁ z₂ hz₂ heq => permBits_inj hbij (Finset.mem_range.mp hz₁) (Finset.mem_range.mp hz₂) heq)
        (le_refl _))
    apply Finset.sum_bij (fun z _ => permBits σ z)
    · intro z _; exact Finset.mem_range.mpr (permBits_lt σ z)
    · intro z₁ hz₁ z₂ hz₂ heq
      exact permBits_inj hbij (Finset.mem_range.mp hz₁) (Finset.mem_range.mp hz₂) heq
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hbijF.2.2 (Finset.mem_coe.mpr hy)
      exact ⟨z, Finset.mem_coe.mp hz, rfl⟩
    · intro z hz
      have hz1024 : z < 1024 := Finset.mem_range.mp hz
      rw [hM z hz1024]
      congr 1
      have hprod : (∏ k : Fin 10, if (permBits σ z).testBit k.val then ((q ∘ σ) k : ℝ) else 1 - ((q ∘ σ) k : ℝ)) =
          ∏ k : Fin 10, if z.testBit (eσ k).val then (q (eσ k) : ℝ) else 1 - (q (eσ k) : ℝ) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [testBit_permBits, k.isLt, ↓reduceDIte, Function.comp_apply, eσ, Equiv.ofBijective_apply]
      rw [hprod, Equiv.prod_comp eσ (fun j : Fin 10 => if z.testBit j.val then (q j : ℝ) else 1 - (q j : ℝ))]
  constructor
  · exact havg H fun z hz => by
      have h := hchk.2 z (List.mem_range.mpr hz)
      simp only [beq_iff_eq] at h; exact h.1
  · exact havg T fun z hz => by
      have h := hchk.2 z (List.mem_range.mpr hz)
      simp only [beq_iff_eq] at h; exact h.2

theorem sym_pair_le {H T : ℕ} {a b : Idx} {σ : Fin 10 → Fin 10}
    (hchk : checkSymPerm H T σ = true) (ha : σ a = b) (hb : σ b = a) (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg q' (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) ∧
      (q' a : ℝ) = min (q a : ℝ) (q b : ℝ) ∧
      (q' b : ℝ) = max (q a : ℝ) (q b : ℝ) ∧
      (∀ k, σ k = k → q' k = q k) := by
  by_cases hle : (q a : ℝ) ≤ q b
  · exact ⟨q, rfl, rfl, (min_eq_left hle).symm, (max_eq_right hle).symm, fun _ _ => rfl⟩
  · have h := checkSymPerm_sound hchk q
    have hlt : (q b : ℝ) ≤ q a := le_of_not_ge hle
    refine ⟨q ∘ σ, h.1, h.2, ?_, ?_, fun k hk => by simp [hk]⟩
    · simp only [Function.comp_apply, ha]; exact (min_eq_right hlt).symm
    · simp only [Function.comp_apply, hb]; exact (max_eq_left hlt).symm

theorem sym_swap_le {H T : ℕ} {a b : Idx}
    (hchk : checkSymPerm H T (swapPerm a b) = true) (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg q' (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) ∧
      (q' a : ℝ) = min (q a : ℝ) (q b : ℝ) ∧
      (q' b : ℝ) = max (q a : ℝ) (q b : ℝ) ∧
      (∀ k, k ≠ a → k ≠ b → q' k = q k) := by
  obtain ⟨q', hH, hT, hmin, hmax, hfix⟩ := sym_pair_le (a := a) (b := b) hchk
    (by simp [swapPerm]) (by unfold swapPerm; split_ifs with h <;> simp_all) q
  exact ⟨q', hH, hT, hmin, hmax, fun k ha hb => hfix k (by simp [swapPerm, ha, hb])⟩

theorem sym_s3_sort {H T : ℕ} {a b c : Idx} {σ1 σ2 : Fin 10 → Fin 10}
    (h1 : checkSymPerm H T σ1 = true)
    (h2 : checkSymPerm H T σ2 = true)
    (h1a : σ1 a = b) (h1b : σ1 b = a) (h1c : σ1 c = c)
    (h2b : σ2 b = c) (h2c : σ2 c = b) (h2a : σ2 a = a)
    (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg q' (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) ∧
      (q' a : ℝ) ≤ q' b ∧ (q' b : ℝ) ≤ q' c ∧
      (∀ M : ℝ, (q a : ℝ) ≤ M → (q b : ℝ) ≤ M → (q c : ℝ) ≤ M → (q' c : ℝ) ≤ M) ∧
      (∀ k, σ1 k = k → σ2 k = k → q' k = q k) := by
  obtain ⟨q1, hH1, hT1, h1_a, h1_b, h1fix⟩ := sym_pair_le (a := a) (b := b) h1 h1a h1b q
  obtain ⟨q2, hH2, hT2, h2_b, h2_c, h2fix⟩ := sym_pair_le (a := b) (b := c) h2 h2b h2c q1
  obtain ⟨q3, hH3, hT3, h3_a, h3_b, h3fix⟩ := sym_pair_le (a := a) (b := b) h1 h1a h1b q2
  have h1_c : q1 c = q c := h1fix c h1c
  have h2_a : q2 a = q1 a := h2fix a h2a
  have h3_c : q3 c = q2 c := h3fix c h1c
  refine ⟨q3, hH3.trans (hH2.trans hH1), hT3.trans (hT2.trans hT1), ?_, ?_, ?_, ?_⟩
  · rw [h3_a, h3_b]; exact min_le_max
  · rw [h3_b, h3_c, h2_a, h2_b, h2_c, h1_a, h1_b]
    exact max_le (min_le_of_left_le (le_max_of_le_left (le_max_left _ _))) min_le_max
  · intro M ha hb hc
    rw [h3_c, h2_c, h1_b, h1_c]; exact max_le (max_le ha hb) hc
  · intro k hk1 hk2
    rw [h3fix k hk1, h2fix k hk2, h1fix k hk1]

theorem sym_s4_sort {H T : ℕ} {a b c d : Idx} {σ1 σ2 σ3 : Fin 10 → Fin 10}
    (h1 : checkSymPerm H T σ1 = true)
    (h2 : checkSymPerm H T σ2 = true)
    (h3 : checkSymPerm H T σ3 = true)
    (h1a : σ1 a = b) (h1b : σ1 b = a) (h1c : σ1 c = c) (h1d : σ1 d = d)
    (h2a : σ2 a = a) (h2b : σ2 b = c) (h2c : σ2 c = b) (h2d : σ2 d = d)
    (h3a : σ3 a = a) (h3b : σ3 b = b) (h3c : σ3 c = d) (h3d : σ3 d = c)
    (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg q' (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) ∧
      (q' a : ℝ) ≤ q' b ∧ (q' b : ℝ) ≤ q' c ∧ (q' c : ℝ) ≤ q' d := by
  obtain ⟨q1, hH1, hT1, h1_a, h1_b, _⟩ := sym_pair_le (a := a) (b := b) h1 h1a h1b q
  obtain ⟨q2, hH2, hT2, h2_b, h2_c, h2fix⟩ := sym_pair_le (a := b) (b := c) h2 h2b h2c q1
  obtain ⟨q3, hH3, hT3, h3_c, h3_d, h3fix⟩ := sym_pair_le (a := c) (b := d) h3 h3c h3d q2
  obtain ⟨q4, hH4, hT4, h4ab, h4bc, h4max, h4fix⟩ :=
    sym_s3_sort h1 h2 h1a h1b h1c h2b h2c h2a q3
  have h2_a : q2 a = q1 a := h2fix a h2a
  have h3_a : q3 a = q2 a := h3fix a h3a
  have h3_b : q3 b = q2 b := h3fix b h3b
  have h4_d : q4 d = q3 d := h4fix d h1d h2d
  refine ⟨q4, hH4.trans (hH3.trans (hH2.trans hH1)), hT4.trans (hT3.trans (hT2.trans hT1)), h4ab, h4bc, ?_⟩
  rw [h4_d]
  apply h4max (q3 d : ℝ)
  · rw [h3_a, h2_a, h3_d, h2_c, h1_a, h1_b]; exact le_max_of_le_left (le_max_of_le_left min_le_max)
  · rw [h3_b, h3_d, h2_b, h2_c]; exact le_max_of_le_left min_le_max
  · rw [h3_c, h3_d]; exact min_le_max

theorem sym_d5_min {H T : ℕ} {i0 i1 i2 i3 i4 : Idx}
    {rot refl : Fin 10 → Fin 10}
    (hrot : checkSymPerm H T rot = true)
    (hrefl : checkSymPerm H T refl = true)
    (hr0 : rot i0 = i1) (hr1 : rot i1 = i2) (hr2 : rot i2 = i3) (hr3 : rot i3 = i4) (hr4 : rot i4 = i0)
    (hf0 : refl i0 = i0) (hf1 : refl i1 = i4) (hf4 : refl i4 = i1) (hf2 : refl i2 = i3) (hf3 : refl i3 = i2)
    (q : Idx → I) :
    ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg q' (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) ∧
      (q' i0 : ℝ) ≤ q' i1 ∧ (q' i0 : ℝ) ≤ q' i2 ∧ (q' i0 : ℝ) ≤ q' i3 ∧ (q' i0 : ℝ) ≤ q' i4 ∧
      (q' i1 : ℝ) ≤ q' i4 := by
  let step : (Idx → I) → (Idx → I) := fun p => p ∘ rot
  have hstep : ∀ p, Bundles.avg (step p) (Bundles.ind ∘ read H) = Bundles.avg p (Bundles.ind ∘ read H) ∧
      Bundles.avg (step p) (Bundles.ind ∘ read T) = Bundles.avg p (Bundles.ind ∘ read T) :=
    fun p => checkSymPerm_sound hrot p
  let p0 := q
  let p1 := step p0
  let p2 := step p1
  let p3 := step p2
  let p4 := step p3
  have hp_eq : ∀ p ∈ [p0, p1, p2, p3, p4],
      Bundles.avg p (Bundles.ind ∘ read H) = Bundles.avg q (Bundles.ind ∘ read H) ∧
      Bundles.avg p (Bundles.ind ∘ read T) = Bundles.avg q (Bundles.ind ∘ read T) := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact hstep p0
    · exact ⟨(hstep p1).1.trans (hstep p0).1, (hstep p1).2.trans (hstep p0).2⟩
    · exact ⟨(hstep p2).1.trans ((hstep p1).1.trans (hstep p0).1),
             (hstep p2).2.trans ((hstep p1).2.trans (hstep p0).2)⟩
    · exact ⟨(hstep p3).1.trans ((hstep p2).1.trans ((hstep p1).1.trans (hstep p0).1)),
             (hstep p3).2.trans ((hstep p2).2.trans ((hstep p1).2.trans (hstep p0).2))⟩
  have hex_min : ∃ p ∈ [p0, p1, p2, p3, p4],
      (p i0 : ℝ) ≤ p i1 ∧ (p i0 : ℝ) ≤ p i2 ∧ (p i0 : ℝ) ≤ p i3 ∧ (p i0 : ℝ) ≤ p i4 := by
    let S : Finset Idx := {i0, i1, i2, i3, i4}
    obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S (fun k => (q k : ℝ)) (by simp [S])
    have hi0 : i0 ∈ S := by simp [S]
    have hi1 : i1 ∈ S := by simp [S]
    have hi2 : i2 ∈ S := by simp [S]
    have hi3 : i3 ∈ S := by simp [S]
    have hi4 : i4 ∈ S := by simp [S]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmS
    rcases hmS with rfl | rfl | rfl | rfl | rfl
    · exact ⟨p0, by simp, hmin i1 hi1, hmin i2 hi2, hmin i3 hi3, hmin i4 hi4⟩
    · exact ⟨p1, by simp, by simp [p1, p0, step, hr0, hr1, hr2, hr3, hr4, hmin i2 hi2, hmin i3 hi3, hmin i4 hi4, hmin i0 hi0]⟩
    · exact ⟨p2, by simp, by simp [p2, p1, p0, step, hr0, hr1, hr2, hr3, hr4, hmin i3 hi3, hmin i4 hi4, hmin i0 hi0, hmin i1 hi1]⟩
    · exact ⟨p3, by simp, by simp [p3, p2, p1, p0, step, hr0, hr1, hr2, hr3, hr4, hmin i4 hi4, hmin i0 hi0, hmin i1 hi1, hmin i2 hi2]⟩
    · exact ⟨p4, by simp, by simp [p4, p3, p2, p1, p0, step, hr0, hr1, hr2, hr3, hr4, hmin i0 hi0, hmin i1 hi1, hmin i2 hi2, hmin i3 hi3]⟩
  obtain ⟨p, hpmem, hp1, hp2, hp3, hp4⟩ := hex_min
  obtain ⟨hpH, hpT⟩ := hp_eq p hpmem
  by_cases h14 : (p i1 : ℝ) ≤ p i4
  · exact ⟨p, hpH, hpT, hp1, hp2, hp3, hp4, h14⟩
  · have hrf := checkSymPerm_sound hrefl p
    refine ⟨p ∘ refl, hrf.1.trans hpH, hrf.2.trans hpT, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, hf0, hf1]; exact hp4
    · simp only [Function.comp_apply, hf0, hf2]; exact hp3
    · simp only [Function.comp_apply, hf0, hf3]; exact hp2
    · simp only [Function.comp_apply, hf0, hf4]; exact hp1
    · simp only [Function.comp_apply, hf1, hf4]; linarith

/-! ### 5.2 Boundary Face Soundness (`checkFace_sound`) -/

private lemma foldl_or_bit (l : List Idx) (acc : ℕ) (b : ℕ) :
    (l.foldl (fun a e => a ||| (1 <<< e.val)) acc).testBit b =
      (acc.testBit b || l.any fun e => b == e.val) := by
  induction l generalizing acc with
  | nil => simp
  | cons e es ih =>
    have hbit : (acc ||| (1 <<< e.val)).testBit b = (acc.testBit b || (b == e.val)) := by
      simpa using testBit_or_bit true e.val acc b
    simp only [List.foldl_cons, ih, hbit, List.any_cons, Bool.or_assoc]

private lemma axes_cover_all {axes : List Idx} (hlen : axes.length = 10)
    (hmask : axes.foldl (fun acc e => acc ||| (1 <<< e.val)) 0 = 1023) :
    axes.Nodup ∧ ∀ k : Idx, k ∈ axes := by
  have hmem : ∀ k : Idx, k ∈ axes := by
    intro k
    have htb := congrArg (fun n => n.testBit k.val) hmask
    rw [foldl_or_bit, Nat.zero_testBit, Bool.false_or] at htb
    have h1023 : (1023 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h1023] at htb
    obtain ⟨e, he, hke⟩ := List.any_eq_true.mp htb
    have : k = e := Fin.ext (beq_iff_eq.mp hke)
    rwa [this]
  have hnodup : axes.Nodup := by
    have hsub : (Finset.univ : Finset Idx) ⊆ axes.toFinset := fun k _ => List.mem_toFinset.mpr (hmem k)
    have hcard : 10 ≤ axes.toFinset.card := by
      calc 10 = (Finset.univ : Finset Idx).card := by decide
        _ ≤ axes.toFinset.card := Finset.card_le_card hsub
    have hle : axes.toFinset.card ≤ axes.length := List.toFinset_card_le axes
    have heq : axes.dedup.length = axes.length := by rw [← List.card_toFinset]; omega
    have hded : axes.dedup = axes := (List.dedup_sublist axes).eq_of_length heq
    rw [← hded]; exact List.nodup_dedup axes
  exact ⟨hnodup, hmem⟩

private def mkFaceZ (f : K3K2Face) (b1 b2 b3 bq : Bool) : ℕ :=
  let base := f.bnd.foldl (fun acc p => if p.2 then acc ||| (1 <<< p.1.val) else acc) 0
  let base := if b1 then base ||| (1 <<< f.p1.val) else base
  let base := if b2 then base ||| (1 <<< f.p2.val) else base
  let base := if b3 then base ||| (1 <<< f.p3.val) else base
  if bq then base ||| (1 <<< f.q.val) else base

private lemma testBit_or_if (b : Bool) (e acc k : ℕ) :
    (if b then acc ||| (1 <<< e) else acc).testBit k = (acc.testBit k || (b && (k == e))) := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.true_and]
    by_cases hk : k = e
    · subst hk; simp
    · have hne : (k == e) = false := beq_false_of_ne hk
      rw [hne, Bool.or_false]
      by_cases hle : e ≤ k
      · have hsub : k - e ≠ 0 := by omega
        simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero, hsub]
      · simp [hle]

private lemma testBit_bnd_foldl (bnd : List (Idx × Bool)) (acc k : ℕ) :
    (bnd.foldl (fun a p => if p.2 then a ||| (1 <<< p.1.val) else a) acc).testBit k =
      (acc.testBit k || bnd.any fun p => p.2 && (k == p.1.val)) := by
  induction bnd generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, testBit_or_if, List.any_cons, Bool.or_assoc]

theorem checkFace_sound {H T : ℕ} {f : K3K2Face} {w : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hchk : checkFace H T f = true)
    {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (hbnd : ∀ p ∈ f.bnd, u p.1 = if p.2 then 1 else 0) :
    maskAvg 10 H u * maskAvg 10 T u ≤ w * (maskAvg 10 H u + maskAvg 10 T u) := by
  unfold checkFace at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hlen, hmask⟩, hall⟩ := hchk
  set axes := f.bnd.map Prod.fst ++ [f.p1, f.p2, f.p3, f.q]
  have haxes_len : axes.length = 10 := by simp [axes, hlen]
  obtain ⟨hnodup, hmem⟩ := axes_cover_all haxes_len hmask
  have hfree_not_bnd : ∀ e ∈ [f.p1, f.p2, f.p3, f.q], ∀ p ∈ f.bnd, p.1 ≠ e := by
    intro e he p hp heq
    have h1 : p.1 ∈ f.bnd.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [heq] at h1
    have hdisj := List.nodup_append.mp hnodup
    exact hdisj.2.2 e h1 e he rfl
  have hfree_nodup : ([f.p1, f.p2, f.p3, f.q] : List Idx).Nodup := (List.nodup_append.mp hnodup).2.1
  have hbnd_nodup : (f.bnd.map Prod.fst).Nodup := (List.nodup_append.mp hnodup).1
  have hp12 : f.p1 ≠ f.p2 := by simp at hfree_nodup; exact hfree_nodup.1.1
  have hp13 : f.p1 ≠ f.p3 := by simp at hfree_nodup; exact hfree_nodup.1.2.1
  have hp1q : f.p1 ≠ f.q  := by simp at hfree_nodup; exact hfree_nodup.1.2.2
  have hp23 : f.p2 ≠ f.p3 := by simp at hfree_nodup; exact hfree_nodup.2.1.1
  have hp2q : f.p2 ≠ f.q  := by simp at hfree_nodup; exact hfree_nodup.2.1.2
  have hp3q : f.p3 ≠ f.q  := by simp at hfree_nodup; exact hfree_nodup.2.2
  -- Helper: B2n 10 z u vanishes unless z matches f.bnd, and when z matches f.bnd it collapses to 4 factors!
  have hB_zero : ∀ z < 1024, faceMatchesBnd f.bnd z = false → B2n 10 z u = 0 := by
    intro z _ hfm
    unfold faceMatchesBnd at hfm
    rw [List.all_eq_false] at hfm
    obtain ⟨p, hp, hne⟩ := hfm
    have hne : z.testBit p.1.val ≠ p.2 := fun h => hne (beq_iff_eq.mpr h)
    unfold B2n
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    have hup := hbnd p hp
    cases hp2 : p.2 <;> cases hzb : z.testBit p.1.val
    · exfalso; exact hne (by rw [hp2, hzb])
    · rw [hp2] at hup; simp only [Bool.false_eq_true, ↓reduceIte] at hup; simp only [↓reduceIte, hup]
    · rw [hp2] at hup; simp only [↓reduceIte] at hup; rw [if_neg (by decide), hup]; ring
    · exfalso; exact hne (by rw [hp2, hzb])
  have hB_match : ∀ z < 1024, faceMatchesBnd f.bnd z = true →
      B2n 10 z u =
        (if z.testBit f.p1.val then u f.p1 else 1 - u f.p1) *
        (if z.testBit f.p2.val then u f.p2 else 1 - u f.p2) *
        (if z.testBit f.p3.val then u f.p3 else 1 - u f.p3) *
        (if z.testBit f.q.val  then u f.q  else 1 - u f.q) := by
    intro z _ hfm
    unfold faceMatchesBnd at hfm
    rw [List.all_eq_true] at hfm
    let g : Idx → ℝ := fun k => if z.testBit k.val then u k else 1 - u k
    have hprod_eq : B2n 10 z u = (axes.map g).prod := by
      have huniv : axes.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun k => List.mem_toFinset.mpr (hmem k)
      change ∏ k ∈ Finset.univ, g k = (axes.map g).prod
      rw [← huniv, List.prod_toFinset g hnodup]
    rw [hprod_eq]
    simp only [axes, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hbnd_one : ((f.bnd.map Prod.fst).map g).prod = 1 := by
      apply List.prod_eq_one
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨k, ⟨p, hp, rfl⟩, rfl⟩ := hr
      have htb := beq_iff_eq.mp (hfm p hp)
      have hup := hbnd p hp
      dsimp only [g]
      cases hp2 : p.2 <;> simp [htb, hp2, hup]
    rw [hbnd_one, one_mul]; ring
  -- Evaluate maskAvg 10 M u by summing over the 16 assignments to (b1, b2, b3, bq)!
  have hmk_bits : ∀ b1 b2 b3 bq,
      let z := mkFaceZ f b1 b2 b3 bq
      z < 1024 ∧ faceMatchesBnd f.bnd z = true ∧
      z.testBit f.p1.val = b1 ∧ z.testBit f.p2.val = b2 ∧
      z.testBit f.p3.val = b3 ∧ z.testBit f.q.val = bq := by
    intro b1 b2 b3 bq
    set z := mkFaceZ f b1 b2 b3 bq
    have htb : ∀ k : ℕ, z.testBit k =
        ((f.bnd.any fun p => p.2 && (k == p.1.val)) ||
         (b1 && (k == f.p1.val)) || (b2 && (k == f.p2.val)) ||
         (b3 && (k == f.p3.val)) || (bq && (k == f.q.val))) := fun k => by
      simp only [z, mkFaceZ, testBit_or_if, testBit_bnd_foldl, Nat.zero_testBit, Bool.false_or]
    have hzlt : z < 1024 := by
      change z < 2 ^ 10
      by_contra hge; push Not at hge
      have hne : z / 2 ^ 10 ≠ 0 := (Nat.div_pos hge (by decide)).ne'
      obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero hne
      have h10 : z.testBit (m + 10) = true := by rw [← Nat.testBit_div_two_pow]; exact hm
      rw [htb] at h10
      have hne_all : ∀ e : Idx, (m + 10 == e.val) = false := fun e => beq_false_of_ne (by omega)
      have hany_f : (f.bnd.any fun p => p.2 && (m + 10 == p.1.val)) = false := by
        apply List.any_eq_false.mpr; intro p _; simp [hne_all p.1]
      simp [hany_f, hne_all f.p1, hne_all f.p2, hne_all f.p3, hne_all f.q] at h10
    have hfb : ∀ e ∈ [f.p1, f.p2, f.p3, f.q], (f.bnd.any fun p => p.2 && (e.val == p.1.val)) = false := by
      intro e he; apply List.any_eq_false.mpr; intro p hp
      have hne := hfree_not_bnd e he p hp
      have hne' : (e.val == p.1.val) = false := beq_false_of_ne fun h => hne (Fin.ext h.symm)
      simp [hne']
    have hfm : faceMatchesBnd f.bnd z = true := by
      unfold faceMatchesBnd; rw [List.all_eq_true]; intro p hp
      rw [beq_iff_eq, htb]
      have h1 : (p.1.val == f.p1.val) = false := beq_false_of_ne fun h => hfree_not_bnd f.p1 (by simp) p hp (Fin.ext h)
      have h2 : (p.1.val == f.p2.val) = false := beq_false_of_ne fun h => hfree_not_bnd f.p2 (by simp) p hp (Fin.ext h)
      have h3 : (p.1.val == f.p3.val) = false := beq_false_of_ne fun h => hfree_not_bnd f.p3 (by simp) p hp (Fin.ext h)
      have h4 : (p.1.val == f.q.val)  = false := beq_false_of_ne fun h => hfree_not_bnd f.q  (by simp) p hp (Fin.ext h)
      simp only [h1, h2, h3, h4, Bool.and_false, Bool.or_false]
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · rintro ⟨p', hp', hcond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have heq1 : p.1 = p'.1 := Fin.ext hcond.2
        -- Since `f.bnd.map Prod.fst` is nodup, `p' = p`!
        have hpeq : p' = p := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp'
          have hij : i = j := by
            by_contra hne_ij
            have hnd := List.nodup_iff_injective_getElem.mp hbnd_nodup
            have hmap : (f.bnd.map Prod.fst)[i]'(by simpa) = (f.bnd.map Prod.fst)[j]'(by simpa) := by
              simpa using heq1
            have := @hnd ⟨i, by simpa⟩ ⟨j, by simpa⟩ hmap
            exact hne_ij (Fin.val_eq_of_eq this)
          subst hij; rfl
        rw [← hpeq]; exact hcond.1
      · intro hp2; exact ⟨p, hp, by simp [hp2]⟩
    have hneq_val : ∀ {x y : Idx}, x ≠ y → (x.val == y.val) = false := fun h =>
      beq_false_of_ne fun hv => h (Fin.ext hv)
    refine ⟨hzlt, hfm, ?_, ?_, ?_, ?_⟩
    · rw [htb, hfb f.p1 (by simp), hneq_val hp12, hneq_val hp13, hneq_val hp1q]; simp
    · rw [htb, hfb f.p2 (by simp), hneq_val hp12.symm, hneq_val hp23, hneq_val hp2q]; simp
    · rw [htb, hfb f.p3 (by simp), hneq_val hp13.symm, hneq_val hp23.symm, hneq_val hp3q]; simp
    · rw [htb, hfb f.q  (by simp), hneq_val hp1q.symm, hneq_val hp2q.symm, hneq_val hp3q.symm]; simp
  -- Every z < 1024 matching f.bnd equals mkFaceZ f (b1) (b2) (b3) (bq)!
  have hmk_uniq : ∀ z < 1024, faceMatchesBnd f.bnd z = true →
      z = mkFaceZ f (z.testBit f.p1.val) (z.testBit f.p2.val) (z.testBit f.p3.val) (z.testBit f.q.val) := by
    intro z hz hfm
    obtain ⟨hz', hfm', h1', h2', h3', h4'⟩ := hmk_bits (z.testBit f.p1.val) (z.testBit f.p2.val) (z.testBit f.p3.val) (z.testBit f.q.val)
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 10
    · let idx : Idx := ⟨k, hk⟩
      have hidx := hmem idx
      simp only [axes, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with ⟨p, hp, hpeq⟩ | heq1 | heq2 | heq3 | heq4
      · have h1 := beq_iff_eq.mp (List.all_eq_true.mp hfm p hp)
        have h2 := beq_iff_eq.mp (List.all_eq_true.mp hfm' p hp)
        have hkv : k = p.1.val := (congrArg Fin.val hpeq).symm
        rw [hkv, h1, h2]
      · have hkv : k = f.p1.val := congrArg Fin.val heq1; rw [hkv, h1']
      · have hkv : k = f.p2.val := congrArg Fin.val heq2; rw [hkv, h2']
      · have hkv : k = f.p3.val := congrArg Fin.val heq3; rw [hkv, h3']
      · have hkv : k = f.q.val  := congrArg Fin.val heq4; rw [hkv, h4']
    · have hlt1 : z < 2 ^ k := lt_of_lt_of_le (show z < 2 ^ 10 from hz) (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt2 : mkFaceZ f (z.testBit f.p1.val) (z.testBit f.p2.val) (z.testBit f.p3.val) (z.testBit f.q.val) < 2 ^ k :=
        lt_of_lt_of_le (show _ < 2 ^ 10 from hz') (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  -- Now collapse `maskAvg 10 M u` to a 16-term sum over `Bool × Bool × Bool × Bool`!
  have hsum16 : ∀ (M : ℕ) (pred : Bool → Bool → Bool → Bool → Bool),
      (∀ z < 1024, faceMatchesBnd f.bnd z = true →
        M.testBit z = pred (z.testBit f.p1.val) (z.testBit f.p2.val) (z.testBit f.p3.val) (z.testBit f.q.val)) →
      maskAvg 10 M u =
        ∑ x : Bool × Bool × Bool × Bool,
          (if pred x.1 x.2.1 x.2.2.1 x.2.2.2 then (1 : ℝ) else 0) *
          ((if x.1 then u f.p1 else 1 - u f.p1) *
           (if x.2.1 then u f.p2 else 1 - u f.p2) *
           (if x.2.2.1 then u f.p3 else 1 - u f.p3) *
           (if x.2.2.2 then u f.q else 1 - u f.q)) := by
    intro M pred hM
    unfold maskAvg
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ 10)) (fun z => faceMatchesBnd f.bnd z = true)]
    have hzero_rest : ∑ z ∈ (Finset.range (2 ^ 10)).filter (fun z => ¬(faceMatchesBnd f.bnd z = true)),
        (if M.testBit z then (1 : ℝ) else 0) * ∏ k : Fin 10, (if z.testBit k.val then u k else 1 - u k) = 0 := by
      apply Finset.sum_eq_zero; intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hfm : faceMatchesBnd f.bnd z = false := Bool.eq_false_iff.mpr hz'.2
      have hBz : B2n 10 z u = 0 := hB_zero z (Finset.mem_range.mp hz'.1) hfm
      unfold B2n at hBz; rw [hBz, mul_zero]
    rw [hzero_rest, add_zero]
    symm
    apply Finset.sum_bij (fun (x : Bool × Bool × Bool × Bool) _ => mkFaceZ f x.1 x.2.1 x.2.2.1 x.2.2.2)
    · intro x _
      obtain ⟨hz, hfm, _⟩ := hmk_bits x.1 x.2.1 x.2.2.1 x.2.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hfm⟩
    · intro x₁ _ x₂ _ heq
      obtain ⟨_, _, h1a, h2a, h3a, h4a⟩ := hmk_bits x₁.1 x₁.2.1 x₁.2.2.1 x₁.2.2.2
      obtain ⟨_, _, h1b, h2b, h3b, h4b⟩ := hmk_bits x₂.1 x₂.2.1 x₂.2.2.1 x₂.2.2.2
      rw [heq] at h1a h2a h3a h4a
      apply Prod.ext; exact h1a.symm.trans h1b
      apply Prod.ext; exact h2a.symm.trans h2b
      apply Prod.ext; exact h3a.symm.trans h3b
      exact h4a.symm.trans h4b
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact ⟨(z.testBit f.p1.val, z.testBit f.p2.val, z.testBit f.p3.val, z.testBit f.q.val),
        Finset.mem_univ _, (hmk_uniq z (Finset.mem_range.mp hz'.1) hz'.2).symm⟩
    · intro x _
      obtain ⟨hz, hfm, h1, h2, h3, h4⟩ := hmk_bits x.1 x.2.1 x.2.2.1 x.2.2.2
      have hMz := hM _ hz hfm
      rw [h1, h2, h3, h4] at hMz
      have hBz := hB_match _ hz hfm
      rw [h1, h2, h3, h4] at hBz
      unfold B2n at hBz
      rw [hMz, hBz]
  -- Now split on `f.dual` and apply `k3_k2_face_nonneg` / `k3_k2_face_dual_nonneg`!
  have hp1_u : u f.p1 ∈ Set.Icc (0 : ℝ) 1 := hu f.p1
  have hp2_u : u f.p2 ∈ Set.Icc (0 : ℝ) 1 := hu f.p2
  have hp3_u : u f.p3 ∈ Set.Icc (0 : ℝ) 1 := hu f.p3
  have hq_u  : u f.q  ∈ Set.Icc (0 : ℝ) 1 := hu f.q
  cases hdual : f.dual
  · have hH_eq : maskAvg 10 H u = u f.p1 * u f.p2 * u f.p3 * u f.q := by
      rw [hsum16 H (fun b1 b2 b3 bq => b1 && b2 && b3 && bq) (fun z hz hfm => by
        have h := hall z (List.mem_range.mpr hz); simp [hfm, hdual] at h; exact h.1)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
    have hT_eq : maskAvg 10 T u = (1 - u f.q) *
        ((1 - u f.p1) * (1 - u f.p2) * (1 - u f.p3) +
         u f.p1 * (1 - u f.p2) * (1 - u f.p3) +
         (1 - u f.p1) * u f.p2 * (1 - u f.p3) +
         (1 - u f.p1) * (1 - u f.p2) * u f.p3) := by
      rw [hsum16 T (fun b1 b2 b3 bq => !bq && ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≤ 1))
        (fun z hz hfm => by
          have h := hall z (List.mem_range.mpr hz); simp [hfm, hdual] at h; exact h.2)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num; ring
    rw [hH_eq, hT_eq]
    exact k3_k2_face_nonneg hw hp1_u hp2_u hp3_u hq_u
  · have hH_eq : maskAvg 10 H u = u f.q *
        (u f.p1 * u f.p2 * u f.p3 +
         (1 - u f.p1) * u f.p2 * u f.p3 +
         u f.p1 * (1 - u f.p2) * u f.p3 +
         u f.p1 * u f.p2 * (1 - u f.p3)) := by
      rw [hsum16 H (fun b1 b2 b3 bq => bq && ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≥ 2))
        (fun z hz hfm => by
          have h := hall z (List.mem_range.mpr hz); simp [hfm, hdual] at h; exact h.2)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num; ring
    have hT_eq : maskAvg 10 T u = (1 - u f.p1) * (1 - u f.p2) * (1 - u f.p3) * (1 - u f.q) := by
      rw [hsum16 T (fun b1 b2 b3 bq => !b1 && !b2 && !b3 && !bq)
        (fun z hz hfm => by
          have h := hall z (List.mem_range.mpr hz); simp [hfm, hdual] at h; exact h.1)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
    rw [hH_eq, hT_eq]
    exact k3_k2_face_dual_nonneg hw hp1_u hp2_u hp3_u hq_u

/-! ### 5.3 `mulVFloor` and Telescopic Boundary Tangent Soundness -/

private lemma lane_shiftMask_all (S3 m r : ℕ) (hrm : m + r ≤ W)
    (hbound : ∀ i, lane S3 i < 2 ^ (m + r)) (i : ℕ) :
    lane ((S3 >>> r) &&& buildAll ((1 <<< m) - 1)) i = if i < N3 then lane S3 i / 2 ^ r else 0 := by
  have hm : ∀ j, lane (buildAll ((1 <<< m) - 1)) j = if j < N3 then (1 <<< m) - 1 else 0 :=
    lane_buildAll (by
      have h1 : (1 <<< m) = 2 ^ m := by simp [Nat.shiftLeft_eq]
      rw [h1]
      have h2 : 2 ^ m ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 0 < 2 ^ m := Nat.two_pow_pos m
      omega)
  rw [lane_land, hm]
  by_cases hi : i < N3
  · rw [if_pos hi, if_pos hi, lane_shiftRight_masked_gen hrm (hbound i)]
  · rw [if_neg hi, if_neg hi, Nat.and_zero]

lemma mulVFloor_sound {v4 S3 : ℕ} (hv4 : v4 ≤ 7)
    (hSbound : ∀ i, lane S3 i ≤ 2 ^ 27) :
    (∀ i ≥ N3, lane (mulVFloor v4 S3) i = 0) ∧
    (∀ i, lane (mulVFloor v4 S3) i ≤ 10000000) ∧
    (∀ i < N3,
      let v : ℝ := ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ)
      v * (lane S3 i : ℝ) - 64 ≤ (lane (mulVFloor v4 S3) i : ℝ) ∧
      (lane (mulVFloor v4 S3) i : ℝ) ≤ v * (lane S3 i : ℝ)) := by
  have hlt32 : ∀ i, lane S3 i < 2 ^ 32 := fun i => by have := hSbound i; omega
  have h1 : ∀ i, lane ((S3 >>> 8) &&& ALL_LO24) i = if i < N3 then lane S3 i / 2 ^ 8 else 0 :=
    lane_shiftMask_all S3 24 8 (by decide) hlt32
  have h2 : ∀ i, lane ((S3 >>> 12) &&& ALL_LO20) i = if i < N3 then lane S3 i / 2 ^ 12 else 0 :=
    lane_shiftMask_all S3 20 12 (by decide) hlt32
  have h3 : ∀ i, lane ((S3 >>> 16) &&& ALL_LO16) i = if i < N3 then lane S3 i / 2 ^ 16 else 0 :=
    lane_shiftMask_all S3 16 16 (by decide) hlt32
  have h4 : ∀ i, lane ((S3 >>> 20) &&& ALL_LO12) i = if i < N3 then lane S3 i / 2 ^ 20 else 0 :=
    lane_shiftMask_all S3 12 20 (by decide) hlt32
  have h5 : ∀ i, lane ((S3 >>> 24) &&& ALL_LO8)  i = if i < N3 then lane S3 i / 2 ^ 24 else 0 :=
    lane_shiftMask_all S3 8  24 (by decide) hlt32
  set t1 := 17 * ((S3 >>> 8) &&& ALL_LO24)
  set t2 := 12 * ((S3 >>> 12) &&& ALL_LO20)
  set t3 := 13 * ((S3 >>> 16) &&& ALL_LO16)
  set t4 := 15 * ((S3 >>> 20) &&& ALL_LO12)
  set t5 := v4 * ((S3 >>> 24) &&& ALL_LO8)
  have ht1 : ∀ i, lane t1 i = if i < N3 then 17 * (lane S3 i / 2 ^ 8) else 0 := fun i => by
    rw [lane_mul_const 17 (fun j => by rw [h1]; have := hSbound j; split_ifs <;> rw [two_pow_W_eq] <;> omega), h1]
    split_ifs <;> omega
  have ht2 : ∀ i, lane t2 i = if i < N3 then 12 * (lane S3 i / 2 ^ 12) else 0 := fun i => by
    rw [lane_mul_const 12 (fun j => by rw [h2]; have := hSbound j; split_ifs <;> rw [two_pow_W_eq] <;> omega), h2]
    split_ifs <;> omega
  have ht3 : ∀ i, lane t3 i = if i < N3 then 13 * (lane S3 i / 2 ^ 16) else 0 := fun i => by
    rw [lane_mul_const 13 (fun j => by rw [h3]; have := hSbound j; split_ifs <;> rw [two_pow_W_eq] <;> omega), h3]
    split_ifs <;> omega
  have ht4 : ∀ i, lane t4 i = if i < N3 then 15 * (lane S3 i / 2 ^ 20) else 0 := fun i => by
    rw [lane_mul_const 15 (fun j => by rw [h4]; have := hSbound j; split_ifs <;> rw [two_pow_W_eq] <;> omega), h4]
    split_ifs <;> omega
  have ht5 : ∀ i, lane t5 i = if i < N3 then v4 * (lane S3 i / 2 ^ 24) else 0 := fun i => by
    rw [lane_mul_const v4 (fun j => by
      rw [h5]; have hSj := hSbound j; have hq : lane S3 j / 2 ^ 24 ≤ 8 := by omega
      split_ifs <;> rw [two_pow_W_eq] <;> nlinarith), h5]
    split_ifs <;> omega
  have hle1 : ∀ i, lane t1 i ≤ 9000000 := fun i => by rw [ht1]; have := hSbound i; split_ifs <;> omega
  have hle2 : ∀ i, lane t2 i ≤ 400000  := fun i => by rw [ht2]; have := hSbound i; split_ifs <;> omega
  have hle3 : ∀ i, lane t3 i ≤ 30000   := fun i => by rw [ht3]; have := hSbound i; split_ifs <;> omega
  have hle4 : ∀ i, lane t4 i ≤ 2000    := fun i => by rw [ht4]; have := hSbound i; split_ifs <;> omega
  have hle5 : ∀ i, lane t5 i ≤ 100     := fun i => by
    rw [ht5]; split_ifs
    · have hSi := hSbound i
      have hq : lane S3 i / 2 ^ 24 ≤ 8 := by omega
      exact le_trans (Nat.mul_le_mul hv4 hq) (by decide)
    · omega
  have ha12 : ∀ i, lane (t1 + t2) i = lane t1 i + lane t2 i :=
    lane_add_of_bound fun i => by have := hle1 i; have := hle2 i; rw [two_pow_W_eq]; omega
  have ha123 : ∀ i, lane (t1 + t2 + t3) i = lane t1 i + lane t2 i + lane t3 i := fun i => by
    rw [lane_add_of_bound (fun j => by rw [ha12]; have := hle1 j; have := hle2 j; have := hle3 j; rw [two_pow_W_eq]; omega), ha12]
  have ha1234 : ∀ i, lane (t1 + t2 + t3 + t4) i = lane t1 i + lane t2 i + lane t3 i + lane t4 i := fun i => by
    rw [lane_add_of_bound (fun j => by rw [ha123]; have := hle1 j; have := hle2 j; have := hle3 j; have := hle4 j; rw [two_pow_W_eq]; omega), ha123]
  have hsum : ∀ i, lane (mulVFloor v4 S3) i = lane t1 i + lane t2 i + lane t3 i + lane t4 i + lane t5 i := fun i => by
    change lane (t1 + t2 + t3 + t4 + t5) i = _
    rw [lane_add_of_bound (fun j => by rw [ha1234]; have := hle1 j; have := hle2 j; have := hle3 j; have := hle4 j; have := hle5 j; rw [two_pow_W_eq]; omega), ha1234]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; rw [hsum, ht1, ht2, ht3, ht4, ht5]; simp [show ¬(i < N3) by omega]
  · intro i; rw [hsum]; have := hle1 i; have := hle2 i; have := hle3 i; have := hle4 i; have := hle5 i; omega
  · intro i hi
    rw [hsum, ht1, ht2, ht3, ht4, ht5, if_pos hi, if_pos hi, if_pos hi, if_pos hi, if_pos hi]
    set s := lane S3 i
    have hdiv : ∀ (k : ℕ), 0 < k → ((s : ℝ) / (k : ℝ)) - 1 ≤ ((s / k : ℕ) : ℝ) ∧ ((s / k : ℕ) : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
      intro k hk
      have h1' : k * (s / k) ≤ s := Nat.mul_div_le s k
      have h2' : s < k * (s / k + 1) := by
        have := Nat.div_add_mod s k
        have := Nat.mod_lt s hk
        nlinarith
      have hr1 : (k : ℝ) * ((s / k : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1'
      have hr2 : (s : ℝ) < (k : ℝ) * (((s / k : ℕ) : ℝ) + 1) := by exact_mod_cast h2'
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hkpos]; linarith
      · rw [le_div_iff₀ hkpos]; linarith
    have d8  := hdiv (2 ^ 8)  (by decide)
    have d12 := hdiv (2 ^ 12) (by decide)
    have d16 := hdiv (2 ^ 16) (by decide)
    have d20 := hdiv (2 ^ 20) (by decide)
    have d24 := hdiv (2 ^ 24) (by decide)
    have hv4_r : (0 : ℝ) ≤ (v4 : ℝ) ∧ (v4 : ℝ) ≤ 7 := ⟨Nat.cast_nonneg _, by exact_mod_cast hv4⟩
    have hv_eq : ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) =
        17 / (2 ^ 8 : ℝ) + 12 / (2 ^ 12 : ℝ) + 13 / (2 ^ 16 : ℝ) + 15 / (2 ^ 20 : ℝ) + (v4 : ℝ) / (2 ^ 24 : ℝ) := by
      push_cast; ring
    dsimp only
    rw [hv_eq]
    push_cast at d8 d12 d16 d20 d24 ⊢
    constructor <;> nlinarith

def exactRestrict (er : Idx) (bv : Bool) (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  let s := pow3 er.val
  let b := i - dig er.val i * s
  if bv then e (b + 2 * s) else e b

lemma evalReal_exactRestrict (er : Idx) (bv : Bool) (e : ℕ → ℝ) (u : Fin 10 → ℝ) :
    evalReal (exactRestrict er bv e) u = evalReal e (Function.update u er (if bv then 1 else 0)) := by
  unfold evalReal
  rw [sum_range_N3_by_axis er, sum_range_N3_by_axis er]
  apply Finset.sum_congr rfl
  intro i hi
  have hd0 : dig er.val i = 0 := (Finset.mem_filter.mp hi).2
  set s := pow3 er.val
  have hd1 : dig er.val (i + s) = 1 := by
    unfold dig; rw [show i + s = i + 1 * s by ring, Nat.add_mul_div_right _ _ (pow3_pos er.val)]
    unfold dig at hd0; omega
  have hd2 : dig er.val (i + 2 * s) = 2 := by
    unfold dig; rw [Nat.add_mul_div_right _ _ (pow3_pos er.val)]
    unfold dig at hd0; omega
  have hr0 : exactRestrict er bv e i = if bv then e (i + 2 * s) else e i := by
    unfold exactRestrict; simp [hd0, s]
  have hr1 : exactRestrict er bv e (i + s) = if bv then e (i + 2 * s) else e i := by
    unfold exactRestrict; simp [hd1, s]
  have hr2 : exactRestrict er bv e (i + 2 * s) = if bv then e (i + 2 * s) else e i := by
    unfold exactRestrict; simp [hd2, s]
  rw [hr0, hr1, hr2]
  have hBu := B10_split_axis er i hd0 u
  have hBv := B10_split_axis er i hd0 (Function.update u er (if bv then 1 else 0))
  have hrest :
      (∏ j ∈ Finset.univ.erase er, bern2 (dig j.val i) (Function.update u er (if bv then 1 else 0) j)) =
      (∏ j ∈ Finset.univ.erase er, bern2 (dig j.val i) (u j)) := by
    apply Finset.prod_congr rfl; intro j hj
    have hne : j ≠ er := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hBu.1, hBu.2.1, hBu.2.2, hBv.1, hBv.2.1, hBv.2.2, hrest]
  cases bv <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, bern2] <;> ring

private lemma tan_base_dig (er : Idx) (i : ℕ) :
    let s := pow3 er.val
    let b := i - dig er.val i * s
    dig er.val b = 0 ∧ i = b + dig er.val i * s ∧ (i < N3 → b < N3) := by
  intro s b
  have hs : 0 < s := pow3_pos er.val
  have hd : dig er.val i < 3 := Nat.mod_lt _ (by omega)
  have hle : dig er.val i * s ≤ i := by
    have hq : dig er.val i ≤ i / s := Nat.mod_le _ 3
    calc dig er.val i * s ≤ (i / s) * s := Nat.mul_le_mul_right s hq
      _ ≤ i := Nat.div_mul_le_self i s
  have hi_eq : i = b + dig er.val i * s := (Nat.sub_add_cancel hle).symm
  have hdiv_b : b / s = i / s - dig er.val i := by
    have h1 : i / s = b / s + dig er.val i := by
      conv_lhs => rw [hi_eq]; exact Nat.add_mul_div_right b (dig er.val i) hs
    exact (Nat.sub_eq_of_eq_add h1).symm
  have hdig_b : dig er.val b = 0 := by
    unfold dig; change b / s % 3 = 0; rw [hdiv_b]
    change (i / s - (i / s) % 3) % 3 = 0
    have := Nat.div_add_mod (i / s) 3
    have : i / s - (i / s) % 3 = 3 * ((i / s) / 3) := by omega
    rw [this, Nat.mul_mod_right]
  exact ⟨hdig_b, hi_eq, fun hi => by omega⟩

set_option maxHeartbeats 800000 in
lemma tanCheckStep_sound {B err sosMask : ℕ} {er : Idx} {bv : Bool}
    {e : ℕ → ℝ} {loE hiE : ℝ}
    (_hBzero : ∀ i ≥ N3, lane B i = 0)
    (hBrange : ∀ i < N3, 3 * 2 ^ 26 ≤ lane B i ∧ lane B i ≤ 2 ^ 28 + 10000000)
    (hBapprox : ∀ i < N3, e i - loE ≤ (lane B i : ℝ) - (BIAS : ℝ) ∧
      (lane B i : ℝ) - (BIAS : ℝ) ≤ e i + hiE)
    (herr_sum : loE + hiE ≤ (err : ℝ))
    (herr_lt : err < 2 ^ 25)
    (hok : (tanCheckStep B er bv err sosMask).1 = true) :
    let B' := (tanCheckStep B er bv err sosMask).2
    (∀ i ≥ N3, lane B' i = 0) ∧
    (∀ i < N3, 3 * 2 ^ 26 ≤ lane B' i ∧ lane B' i ≤ 2 ^ 28 + 10000000) ∧
    (∀ i < N3, exactRestrict er bv e i - loE ≤ (lane B' i : ℝ) - (BIAS : ℝ) ∧
      (lane B' i : ℝ) - (BIAS : ℝ) ≤ exactRestrict er bv e i + hiE) ∧
    (∀ u : Fin 10 → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ 1) →
      evalReal e (Function.update u er (if bv then 1 else 0)) ≤ evalReal e u) := by
  unfold tanCheckStep at hok ⊢
  rw [getAx_eq, getBias0_eq] at hok ⊢
  set ax := mkAxis er.val
  set s := pow3 er.val
  have hs_eq : ax.s = W * s := rfl
  have hk10 : er.val < 10 := er.isLt
  have hlt32 : (1 <<< 32) - 1 < 2 ^ W := by rw [two_pow_W_eq]; decide
  have hm0 : ∀ i, lane ax.m0 i = if i < N3 ∧ dig er.val i = 0 then (1 <<< 32) - 1 else 0 :=
    lane_buildDig0 hk10 hlt32
  have hm1 : ∀ i, lane ax.m1 i = if s ≤ i ∧ i - s < N3 ∧ dig er.val (i - s) = 0 then (1 <<< 32) - 1 else 0 := fun i => by
    change lane (ax.m0 <<< (W * s)) i = _
    rw [lane_shiftLeft, hm0]; by_cases h : s ≤ i <;> simp [h]
  have hm2 : ∀ i, lane ax.m2 i = if 2 * s ≤ i ∧ i - 2 * s < N3 ∧ dig er.val (i - 2 * s) = 0 then (1 <<< 32) - 1 else 0 := fun i => by
    change lane (ax.m0 <<< (2 * (W * s))) i = _
    rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftLeft, hm0]; by_cases h : 2 * s ≤ i <;> simp [h]
  have hone0 : ∀ i, lane ax.one0 i = if i < N3 ∧ dig er.val i = 0 then 1 else 0 :=
    lane_buildDig0 hk10 (by rw [two_pow_W_eq]; decide)
  have hbias0 : ∀ i, lane (buildDig0 er.val BIAS) i = if i < N3 ∧ dig er.val i = 0 then BIAS else 0 :=
    lane_buildDig0 hk10 (by unfold BIAS; rw [two_pow_W_eq]; decide)
  set b0 := B &&& ax.m0
  set b1 := (B &&& ax.m1) >>> ax.s
  set b2 := (B &&& ax.m2) >>> (2 * ax.s)
  set bias0 := buildDig0 er.val BIAS
  set err0 := err * ax.one0
  have hb0 : ∀ i, lane b0 i = if i < N3 ∧ dig er.val i = 0 then lane B i else 0 := fun i => by
    rw [lane_land, hm0]
    by_cases h : i < N3 ∧ dig er.val i = 0
    · rw [if_pos h, if_pos h, show (1 <<< 32) - 1 = 2 ^ W - 1 by rw [two_pow_W_eq]; decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt B i)]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have hb1 : ∀ i, lane b1 i = if i < N3 ∧ dig er.val i = 0 then lane B (i + s) else 0 := fun i => by
    change lane ((B &&& ax.m1) >>> (W * s)) i = _
    rw [lane_shiftRight_lanes, lane_land, hm1]
    have hge : s ≤ i + s := Nat.le_add_left s i
    simp only [hge, Nat.add_sub_cancel, true_and]
    by_cases h : i < N3 ∧ dig er.val i = 0
    · rw [if_pos h, if_pos h, show (1 <<< 32) - 1 = 2 ^ W - 1 by rw [two_pow_W_eq]; decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt B (i + s))]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have hb2 : ∀ i, lane b2 i = if i < N3 ∧ dig er.val i = 0 then lane B (i + 2 * s) else 0 := fun i => by
    change lane ((B &&& ax.m2) >>> (2 * (W * s))) i = _
    rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftRight_lanes, lane_land, hm2]
    have hge : 2 * s ≤ i + 2 * s := Nat.le_add_left (2 * s) i
    simp only [hge, Nat.add_sub_cancel, true_and]
    by_cases h : i < N3 ∧ dig er.val i = 0
    · rw [if_pos h, if_pos h, show (1 <<< 32) - 1 = 2 ^ W - 1 by rw [two_pow_W_eq]; decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt B (i + 2 * s))]
    · rw [if_neg h, if_neg h, Nat.and_zero]
  have herr0 : ∀ i, lane err0 i = if i < N3 ∧ dig er.val i = 0 then err else 0 := fun i => by
    rw [lane_mul_const err (fun j => by rw [hone0]; split_ifs <;> rw [two_pow_W_eq] <;> omega), hone0]
    split_ifs <;> omega
  -- Helper for (bias0 + X) - (Y + err0)
  have hdiff_lane : ∀ (X Y : ℕ) (fX fY : ℕ → ℕ),
      (∀ i, lane X i = if i < N3 ∧ dig er.val i = 0 then fX i else 0) →
      (∀ i, lane Y i = if i < N3 ∧ dig er.val i = 0 then fY i else 0) →
      (∀ i < N3, dig er.val i = 0 → 3 * 2 ^ 26 ≤ fX i ∧ fX i ≤ 2 ^ 28 + 10000000) →
      (∀ i < N3, dig er.val i = 0 → 3 * 2 ^ 26 ≤ fY i ∧ fY i ≤ 2 ^ 28 + 10000000) →
      (∀ i, lane ((bias0 + X) - (Y + err0)) i =
        if i < N3 ∧ dig er.val i = 0 then BIAS + fX i - (fY i + err) else 0) ∧
      (∀ i, lane ((bias0 + X) - (Y + err0)) i < 2 ^ 29) := by
    intro X Y fX fY hX hY hXr hYr
    have hadd1 : ∀ i, lane (bias0 + X) i = if i < N3 ∧ dig er.val i = 0 then BIAS + fX i else 0 := fun i => by
      rw [lane_add_of_bound (fun j => by
        rw [hbias0, hX]; split_ifs with h
        · have := hXr j h.1 h.2; unfold BIAS; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega), hbias0, hX]
      split_ifs <;> omega
    have hadd2 : ∀ i, lane (Y + err0) i = if i < N3 ∧ dig er.val i = 0 then fY i + err else 0 := fun i => by
      rw [lane_add_of_bound (fun j => by
        rw [hY, herr0]; split_ifs with h
        · have := hYr j h.1 h.2; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega), hY, herr0]
      split_ifs <;> omega
    have hsub := (lane_sub_of_le_aux N3 (bias0 + X) (Y + err0)
      (fun i hi => by rw [hadd1, if_neg (by omega)])
      (fun i hi => by rw [hadd2, if_neg (by omega)])
      (fun i => by
        rw [hadd1, hadd2]; split_ifs with h
        · have := hXr i h.1 h.2; have := hYr i h.1 h.2; unfold BIAS; omega
        · omega)).2
    have hres : ∀ i, lane ((bias0 + X) - (Y + err0)) i =
        if i < N3 ∧ dig er.val i = 0 then BIAS + fX i - (fY i + err) else 0 := fun i => by
      rw [hsub i, hadd1, hadd2]; split_ifs <;> omega
    refine ⟨hres, fun i => ?_⟩
    rw [hres]; split_ifs with h
    · have := hXr i h.1 h.2; have := hYr i h.1 h.2; unfold BIAS; omega
    · omega
  have hr0 : ∀ i < N3, dig er.val i = 0 → 3 * 2 ^ 26 ≤ lane B i ∧ lane B i ≤ 2 ^ 28 + 10000000 :=
    fun i hi _ => hBrange i hi
  have hr1 : ∀ i < N3, dig er.val i = 0 → 3 * 2 ^ 26 ≤ lane B (i + s) ∧ lane B (i + s) ≤ 2 ^ 28 + 10000000 :=
    fun i hi hd0 => hBrange (i + s) (by simpa [s] using shift_lt_N3 (k := er) (r := 1) (by omega) hi hd0)
  have hr2 : ∀ i < N3, dig er.val i = 0 → 3 * 2 ^ 26 ≤ lane B (i + 2 * s) ∧ lane B (i + 2 * s) ≤ 2 ^ 28 + 10000000 :=
    fun i hi hd0 => hBrange (i + 2 * s) (shift_lt_N3 (k := er) (r := 2) (by omega) hi hd0)
  -- Characterize q0 and q1
  set q0 := if bv then (bias0 + b1) - (b2 + err0) else (bias0 + b1) - (b0 + err0)
  set q1 := if bv then (bias0 + b0) - (b2 + err0) else (bias0 + b2) - (b0 + err0)
  have hq0_spec : (∀ i, lane q0 i = if i < N3 ∧ dig er.val i = 0 then
      if bv then BIAS + lane B (i + s) - (lane B (i + 2 * s) + err)
      else BIAS + lane B (i + s) - (lane B i + err) else 0) ∧ (∀ i, lane q0 i < 2 ^ 29) := by
    cases bv
    · simpa [q0] using hdiff_lane b1 b0 (fun i => lane B (i + s)) (fun i => lane B i) hb1 hb0 hr1 hr0
    · simpa [q0] using hdiff_lane b1 b2 (fun i => lane B (i + s)) (fun i => lane B (i + 2 * s)) hb1 hb2 hr1 hr2
  have hq1_spec : (∀ i, lane q1 i = if i < N3 ∧ dig er.val i = 0 then
      if bv then BIAS + lane B i - (lane B (i + 2 * s) + err)
      else BIAS + lane B (i + 2 * s) - (lane B i + err) else 0) ∧ (∀ i, lane q1 i < 2 ^ 29) := by
    cases bv
    · simpa [q1] using hdiff_lane b2 b0 (fun i => lane B (i + 2 * s)) (fun i => lane B i) hb2 hb0 hr2 hr0
    · simpa [q1] using hdiff_lane b0 b2 (fun i => lane B i) (fun i => lane B (i + 2 * s)) hb0 hb2 hr0 hr2
  -- Characterize D = q0 + (bias0 <<< ax.s) + (q1 <<< (2 * ax.s))
  set D := q0 + (bias0 <<< ax.s) + (q1 <<< (2 * ax.s))
  have hsh_b : ∀ i, lane (bias0 <<< ax.s) i = if i < N3 ∧ dig er.val i = 1 then BIAS else 0 := fun i => by
    change lane (bias0 <<< (W * s)) i = _
    rw [lane_shiftLeft, hbias0]
    by_cases hle : s ≤ i
    · rw [if_pos hle]
      have hdiv : (i - s) / s + 1 = i / s := by
        have := Nat.add_mul_div_right (i - s) 1 (pow3_pos er.val)
        rw [Nat.one_mul, Nat.sub_add_cancel hle] at this; exact this.symm
      by_cases hc : i - s < N3 ∧ dig er.val (i - s) = 0
      · have hiN : i < N3 := by
          have := shift_lt_N3 (k := er) (r := 1) (by omega) hc.1 hc.2
          rw [Nat.one_mul, Nat.sub_add_cancel hle] at this; exact this
        have hd1 : dig er.val i = 1 := by unfold dig at *; dsimp only [s] at *; omega
        rw [if_pos hc, if_pos ⟨hiN, hd1⟩]
      · rw [if_neg hc]
        by_cases hc2 : i < N3 ∧ dig er.val i = 1
        · exfalso; apply hc; have := pow3_pos er.val; unfold dig at *; dsimp only [s] at *; exact ⟨by omega, by omega⟩
        · rw [if_neg hc2]
    · rw [if_neg hle]
      have hd0 : dig er.val i = 0 := by unfold dig; rw [Nat.div_eq_of_lt (by omega)]
      rw [if_neg (by omega)]
  have hsh_q1 : ∀ i, lane (q1 <<< (2 * ax.s)) i = if i < N3 ∧ dig er.val i = 2 then lane q1 (i - 2 * s) else 0 := fun i => by
    change lane (q1 <<< (2 * (W * s))) i = _
    rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftLeft]
    by_cases hle : 2 * s ≤ i
    · rw [if_pos hle]
      have hdiv : (i - 2 * s) / s + 2 = i / s := by
        have := Nat.add_mul_div_right (i - 2 * s) 2 (pow3_pos er.val)
        rw [Nat.sub_add_cancel hle] at this; exact this.symm
      by_cases hc : i < N3 ∧ dig er.val i = 2
      · rw [if_pos hc]
      · rw [if_neg hc, hq1_spec.1 (i - 2 * s)]
        have hnot : ¬(i - 2 * s < N3 ∧ dig er.val (i - 2 * s) = 0) := by
          intro hgood
          apply hc
          have hiN : i < N3 := by
            have := shift_lt_N3 (k := er) (r := 2) (by omega) hgood.1 hgood.2
            rwa [Nat.sub_add_cancel hle] at this
          have hd2 : dig er.val i = 2 := by unfold dig at *; dsimp only [s] at *; omega
          exact ⟨hiN, hd2⟩
        rw [if_neg hnot]
    · rw [if_neg hle]
      have hlt : i / pow3 er.val < 2 := (Nat.div_lt_iff_lt_mul (pow3_pos er.val)).mpr (by omega)
      have hdne : dig er.val i ≠ 2 := by unfold dig; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [if_neg (by omega)]
  have hD_lane : ∀ i, lane D i =
      if i < N3 ∧ dig er.val i = 0 then lane q0 i
      else if i < N3 ∧ dig er.val i = 1 then BIAS
      else if i < N3 ∧ dig er.val i = 2 then lane q1 (i - 2 * s) else 0 := fun i => by
    have hb01 : ∀ j, lane q0 j + lane (bias0 <<< ax.s) j < 2 ^ W := fun j => by
      rw [hsh_b]
      by_cases h0 : j < N3 ∧ dig er.val j = 0
      · rw [if_neg (by omega), Nat.add_zero]; have := hq0_spec.2 j; rw [two_pow_W_eq]; omega
      · have hq0z : lane q0 j = 0 := by rw [hq0_spec.1, if_neg h0]
        rw [hq0z, Nat.zero_add]; split_ifs
        · unfold BIAS; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
    have h01 : ∀ j, lane (q0 + (bias0 <<< ax.s)) j =
        if j < N3 ∧ dig er.val j = 0 then lane q0 j
        else if j < N3 ∧ dig er.val j = 1 then BIAS else 0 := fun j => by
      rw [lane_add_of_bound hb01, hsh_b]
      by_cases h0 : j < N3 ∧ dig er.val j = 0
      · simp [h0]
      · have hq0z : lane q0 j = 0 := by rw [hq0_spec.1, if_neg h0]
        simp [h0, hq0z]
    have hb012 : ∀ j, lane (q0 + (bias0 <<< ax.s)) j + lane (q1 <<< (2 * ax.s)) j < 2 ^ W := fun j => by
      rw [h01, hsh_q1]; split_ifs
      · omega
      · have := hq0_spec.2 j; rw [two_pow_W_eq]; omega
      · omega
      · unfold BIAS; rw [two_pow_W_eq]; omega
      · have := hq1_spec.2 (j - 2 * s); rw [two_pow_W_eq]; omega
      · rw [two_pow_W_eq]; omega
    change lane (q0 + (bias0 <<< ax.s) + (q1 <<< (2 * ax.s))) i = _
    rw [lane_add_of_bound hb012, h01, hsh_q1]
    by_cases h0 : i < N3 ∧ dig er.val i = 0
    · simp [h0]
    · by_cases h1 : i < N3 ∧ dig er.val i = 1
      · simp [h1]
      · simp [h0, h1]
  have hD_zero : ∀ i ≥ N3, lane D i = 0 := fun i hi => by rw [hD_lane]; simp [show ¬(i < N3) by omega]
  have hD_lt : ∀ i, lane D i < 2 ^ 29 := fun i => by
    rw [hD_lane]; split_ifs
    · exact hq0_spec.2 i
    · unfold BIAS; decide
    · exact hq1_spec.2 (i - 2 * s)
    · decide
  -- SOS soundness on D!
  have hsos := sosApply20_sound sosMask hD_zero hD_lt
  have hD_nonneg : ∀ t : Fin 10 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) → 0 ≤ evalD D t := fun t ht =>
    le_trans (evalD_nonneg_of_top4 hok ht) (hsos.2.2 t ht)
  -- Characterize B' = face + (face <<< ax.s) + (face <<< (2 * ax.s))
  set face := if bv then b2 else b0
  set B' := face + (face <<< ax.s) + (face <<< (2 * ax.s))
  have hface_lane : ∀ i, lane face i = if i < N3 ∧ dig er.val i = 0 then
      (if bv then lane B (i + 2 * s) else lane B i) else 0 := fun i => by
    cases bv <;> simp [face, hb0, hb2]
  have hB'_lane : ∀ i, lane B' i = if i < N3 then
      let b := i - dig er.val i * s
      if bv then lane B (b + 2 * s) else lane B b else 0 := fun i => by
    have hf1 : ∀ j, lane (face <<< ax.s) j = if j < N3 ∧ dig er.val j = 1 then lane face (j - s) else 0 := fun j => by
      change lane (face <<< (W * s)) j = _
      rw [lane_shiftLeft]
      by_cases hle : s ≤ j
      · rw [if_pos hle]
        have hdiv : (j - s) / s + 1 = j / s := by
          have := Nat.add_mul_div_right (j - s) 1 (pow3_pos er.val)
          rw [Nat.one_mul, Nat.sub_add_cancel hle] at this; exact this.symm
        by_cases hc : j < N3 ∧ dig er.val j = 1
        · rw [if_pos hc]
        · rw [if_neg hc, hface_lane (j - s)]
          have hnot : ¬(j - s < N3 ∧ dig er.val (j - s) = 0) := by
            intro hgood; apply hc
            have hjN : j < N3 := by
              have := shift_lt_N3 (k := er) (r := 1) (by omega) hgood.1 hgood.2
              rw [Nat.one_mul, Nat.sub_add_cancel hle] at this; exact this
            exact ⟨hjN, by unfold dig at *; dsimp only [s] at *; omega⟩
          rw [if_neg hnot]
      · rw [if_neg hle]
        have hd0 : dig er.val j = 0 := by unfold dig; rw [Nat.div_eq_of_lt (by omega)]
        rw [if_neg (by omega)]
    have hf2 : ∀ j, lane (face <<< (2 * ax.s)) j = if j < N3 ∧ dig er.val j = 2 then lane face (j - 2 * s) else 0 := fun j => by
      change lane (face <<< (2 * (W * s))) j = _
      rw [show 2 * (W * s) = W * (2 * s) by ring, lane_shiftLeft]
      by_cases hle : 2 * s ≤ j
      · rw [if_pos hle]
        have hdiv : (j - 2 * s) / s + 2 = j / s := by
          have := Nat.add_mul_div_right (j - 2 * s) 2 (pow3_pos er.val)
          rw [Nat.sub_add_cancel hle] at this; exact this.symm
        by_cases hc : j < N3 ∧ dig er.val j = 2
        · rw [if_pos hc]
        · rw [if_neg hc, hface_lane (j - 2 * s)]
          have hnot : ¬(j - 2 * s < N3 ∧ dig er.val (j - 2 * s) = 0) := by
            intro hgood; apply hc
            have hjN : j < N3 := by
              have := shift_lt_N3 (k := er) (r := 2) (by omega) hgood.1 hgood.2
              rwa [Nat.sub_add_cancel hle] at this
            exact ⟨hjN, by unfold dig at *; dsimp only [s] at *; omega⟩
          rw [if_neg hnot]
      · rw [if_neg hle]
        have hlt : j / pow3 er.val < 2 := (Nat.div_lt_iff_lt_mul (pow3_pos er.val)).mpr (by omega)
        have hdne : dig er.val j ≠ 2 := by unfold dig; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [if_neg (by omega)]
    have hfl_lt : ∀ j, lane face j < 2 ^ 29 := fun j => by
      rw [hface_lane]
      by_cases h : j < N3 ∧ dig er.val j = 0
      · rw [if_pos h]
        cases bv
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hr0 j h.1 h.2; omega
        · simp only [↓reduceIte]; have := hr2 j h.1 h.2; omega
      · rw [if_neg h]; decide
    have hb01 : ∀ j, lane face j + lane (face <<< ax.s) j < 2 ^ W := fun j => by
      rw [hf1]; by_cases h0 : j < N3 ∧ dig er.val j = 0
      · rw [if_neg (by omega), Nat.add_zero]; have := hfl_lt j; rw [two_pow_W_eq]; omega
      · rw [hface_lane, if_neg h0, Nat.zero_add]; split_ifs
        · have := hfl_lt (j - s); rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
    have h01 : ∀ j, lane (face + (face <<< ax.s)) j =
        if j < N3 ∧ dig er.val j = 0 then lane face j
        else if j < N3 ∧ dig er.val j = 1 then lane face (j - s) else 0 := fun j => by
      rw [lane_add_of_bound hb01, hf1]
      by_cases h0 : j < N3 ∧ dig er.val j = 0
      · simp [h0]
      · have hfz : lane face j = 0 := by rw [hface_lane, if_neg h0]
        simp [h0, hfz]
    have hb012 : ∀ j, lane (face + (face <<< ax.s)) j + lane (face <<< (2 * ax.s)) j < 2 ^ W := fun j => by
      rw [h01, hf2]; split_ifs
      · omega
      · have := hfl_lt j; rw [two_pow_W_eq]; omega
      · omega
      · have := hfl_lt (j - s); rw [two_pow_W_eq]; omega
      · have := hfl_lt (j - 2 * s); rw [two_pow_W_eq]; omega
      · rw [two_pow_W_eq]; omega
    change lane (face + (face <<< ax.s) + (face <<< (2 * ax.s))) i = _
    rw [lane_add_of_bound hb012, h01, hf2]
    by_cases hiN : i < N3
    · rw [if_pos hiN]
      obtain ⟨hdig_b, hi_eq, hbN⟩ := tan_base_dig er i
      have hbN' : i - dig er.val i * s < N3 := hbN hiN
      have hdlt : dig er.val i < 3 := Nat.mod_lt _ (by omega)
      have hdc : dig er.val i = 0 ∨ dig er.val i = 1 ∨ dig er.val i = 2 := by omega
      rcases hdc with hd | hd | hd
      · simp only [hiN, hd, and_self, ↓reduceIte, Nat.zero_mul, Nat.sub_zero,
          show ¬(0 = 2) by decide, and_false, Nat.add_zero]
        rw [hface_lane, if_pos ⟨hiN, hd⟩]
      · simp only [hiN, hd, and_self, ↓reduceIte, Nat.one_mul,
          show ¬(1 = 0) by decide, show ¬(1 = 2) by decide, and_false, Nat.add_zero]
        rw [hface_lane, if_pos ⟨by simpa [hd] using hbN', by simpa [hd] using hdig_b⟩]
      · simp only [hiN, hd, and_self, ↓reduceIte,
          show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, and_false, Nat.zero_add]
        rw [hface_lane, if_pos ⟨by simpa [hd] using hbN', by simpa [hd] using hdig_b⟩]
    · simp [hiN]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hB'_lane, if_neg (by omega)]
  · intro i hi
    rw [hB'_lane, if_pos hi]
    obtain ⟨hdig_b, _, hbN⟩ := tan_base_dig er i
    set b := i - dig er.val i * s
    have hbN' : b < N3 := hbN hi
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBrange b hbN'
    · simp only [↓reduceIte]; exact hBrange (b + 2 * s) (shift_lt_N3 (k := er) (r := 2) (by omega) hbN' hdig_b)
  · intro i hi
    rw [hB'_lane, if_pos hi]
    obtain ⟨hdig_b, _, hbN⟩ := tan_base_dig er i
    set b := i - dig er.val i * s
    have hbN' : b < N3 := hbN hi
    unfold exactRestrict
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBapprox b hbN'
    · simp only [↓reduceIte]; exact hBapprox (b + 2 * s) (shift_lt_N3 (k := er) (r := 2) (by omega) hbN' hdig_b)
  · -- Prove evalReal e (Function.update u er (if bv then 1 else 0)) ≤ evalReal e u!
    intro u hu
    have hu0 : ∀ j, 0 ≤ Function.update u er 0 j ∧ Function.update u er 0 j ≤ 1 := fun j => by
      by_cases hj : j = er
      · subst hj; simp
      · simp [hj, hu j]
    have hu1 : ∀ j, 0 ≤ Function.update u er 1 j ∧ Function.update u er 1 j ≤ 1 := fun j => by
      by_cases hj : j = er
      · subst hj; simp
      · simp [hj, hu j]
    have hD0 : 0 ≤ evalD D (Function.update u er 0) := hD_nonneg _ hu0
    have hD1 : 0 ≤ evalD D (Function.update u er 1) := hD_nonneg _ hu1
    -- Express evalD D (update u er 0) and evalD D (update u er 1) as sums over dig er i = 0!
    let R := fun i => ∏ j ∈ Finset.univ.erase er, bern2 (dig j.val i) (u j)
    have hR_nn : ∀ i, 0 ≤ R i := fun i => Finset.prod_nonneg fun j _ => bern2_nonneg _ (hu j).1 (hu j).2
    have hR_upd : ∀ (val : ℝ) (i : ℕ),
        (∏ j ∈ Finset.univ.erase er, bern2 (dig j.val i) (Function.update u er val j)) = R i := fun val i => by
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ er := (Finset.mem_erase.mp hj).1; simp [hne]
    have hD0_eq : evalD D (Function.update u er 0) =
        ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0),
          ((lane q0 i : ℝ) - (BIAS : ℝ)) * R i := by
      unfold evalD; rw [sum_range_N3_by_axis er]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      have hB := B10_split_axis er i hi'.2 (Function.update u er 0)
      rw [hB.1, hB.2.1, hB.2.2, hR_upd, hD_lane i, if_pos ⟨Finset.mem_range.mp hi'.1, hi'.2⟩]
      simp [bern2]
    have hD1_eq : evalD D (Function.update u er 1) =
        ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0),
          ((lane q1 i : ℝ) - (BIAS : ℝ)) * R i := by
      unfold evalD; rw [sum_range_N3_by_axis er]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      have hiN : i < N3 := Finset.mem_range.mp hi'.1
      have hd0 : dig er.val i = 0 := hi'.2
      have h2N : i + 2 * s < N3 := shift_lt_N3 (k := er) (r := 2) (by omega) hiN hd0
      have hd2 : dig er.val (i + 2 * s) = 2 := by
        unfold dig; rw [Nat.add_mul_div_right _ _ (pow3_pos er.val)]; unfold dig at hd0; omega
      have hB := B10_split_axis er i hd0 (Function.update u er 1)
      rw [hB.1, hB.2.1, hB.2.2, hR_upd, hD_lane (i + 2 * s)]
      simp [h2N, hd2, bern2, s]
    -- Compare lane q0 / q1 against exact e differences!
    have hlane_diff : ∀ i < N3, dig er.val i = 0 →
        (if bv then ((lane q0 i : ℝ) - (BIAS : ℝ) ≤ e (i + s) - e (i + 2 * s)) ∧
                    ((lane q1 i : ℝ) - (BIAS : ℝ) ≤ e i - e (i + 2 * s))
         else       ((lane q0 i : ℝ) - (BIAS : ℝ) ≤ e (i + s) - e i) ∧
                    ((lane q1 i : ℝ) - (BIAS : ℝ) ≤ e (i + 2 * s) - e i)) := by
      intro i hiN hd0
      have h1N : i + s < N3 := by simpa [s] using shift_lt_N3 (k := er) (r := 1) (by omega) hiN hd0
      have h2N : i + 2 * s < N3 := shift_lt_N3 (k := er) (r := 2) (by omega) hiN hd0
      have ha0 := hBapprox i hiN
      have ha1 := hBapprox (i + s) h1N
      have ha2 := hBapprox (i + 2 * s) h2N
      have hb0' := hr0 i hiN hd0
      have hb1' := hr1 i hiN hd0
      have hb2' := hr2 i hiN hd0
      have hq0i := hq0_spec.1 i
      have hq1i := hq1_spec.1 i
      rw [if_pos ⟨hiN, hd0⟩] at hq0i hq1i
      cases bv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq0i hq1i ⊢
        rw [hq0i, hq1i]
        have hle0 : lane B i + err ≤ BIAS + lane B (i + s) := by unfold BIAS; omega
        have hle1 : lane B i + err ≤ BIAS + lane B (i + 2 * s) := by unfold BIAS; omega
        rw [Nat.cast_sub hle0, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_add, Nat.cast_add]
        constructor <;> linarith
      · simp only [↓reduceIte] at hq0i hq1i ⊢
        rw [hq0i, hq1i]
        have hle0 : lane B (i + 2 * s) + err ≤ BIAS + lane B (i + s) := by unfold BIAS; omega
        have hle1 : lane B (i + 2 * s) + err ≤ BIAS + lane B i := by unfold BIAS; omega
        rw [Nat.cast_sub hle0, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_add, Nat.cast_add]
        constructor <;> linarith
    -- Express evalReal e u - evalReal e (update u er ...) via bern2_sub_zero / bern2_sub_one!
    have hdiff_eval :
        evalReal e u - evalReal e (Function.update u er (if bv then 1 else 0)) =
          if bv then
            (1 - u er) * ((∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e i - e (i + 2 * s)) * R i) * (1 - u er) +
              2 * (∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + s) - e (i + 2 * s)) * R i) * u er)
          else
            u er * (2 * (∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + s) - e i) * R i) * (1 - u er) +
              (∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + 2 * s) - e i) * R i) * u er) := by
      unfold evalReal
      rw [sum_range_N3_by_axis er, sum_range_N3_by_axis er, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0),
          (e i * B10 i u + e (i + s) * B10 (i + s) u + e (i + 2 * s) * B10 (i + 2 * s) u) -
          (e i * B10 i (Function.update u er (if bv then 1 else 0)) +
           e (i + s) * B10 (i + s) (Function.update u er (if bv then 1 else 0)) +
           e (i + 2 * s) * B10 (i + 2 * s) (Function.update u er (if bv then 1 else 0))) =
          if bv then
            (1 - u er) * ((e i - e (i + 2 * s)) * R i * (1 - u er) + 2 * ((e (i + s) - e (i + 2 * s)) * R i) * u er)
          else
            u er * (2 * ((e (i + s) - e i) * R i) * (1 - u er) + (e (i + 2 * s) - e i) * R i * u er) := by
        intro i hi
        have hd0 := (Finset.mem_filter.mp hi).2
        have hBu := B10_split_axis er i hd0 u
        have hBv := B10_split_axis er i hd0 (Function.update u er (if bv then 1 else 0))
        rw [hBu.1, hBu.2.1, hBu.2.2, hBv.1, hBv.2.1, hBv.2.2, hR_upd]
        cases bv
        · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, bern2, R]
          have := bern2_sub_zero (e i) (e (i + s)) (e (i + 2 * s)) (u er)
          linarith [mul_comm (R i) ((e i * (1 - u er) ^ 2 + e (i + s) * (2 * u er * (1 - u er)) + e (i + 2 * s) * u er ^ 2) - e i)]
        · simp only [↓reduceIte, Function.update_self, bern2, R]
          have := bern2_sub_one (e i) (e (i + s)) (e (i + 2 * s)) (u er)
          linarith [mul_comm (R i) ((e i * (1 - u er) ^ 2 + e (i + s) * (2 * u er * (1 - u er)) + e (i + 2 * s) * u er ^ 2) - e (i + 2 * s))]
      rw [Finset.sum_congr rfl hterm]
      cases bv
      · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      · simp only [↓reduceIte, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hu_er := hu er
    have h1uer : 0 ≤ 1 - u er := by linarith [hu_er.2]
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdiff_eval ⊢
      have hS0 : 0 ≤ ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + s) - e i) * R i := by
        rw [hD0_eq] at hD0
        exact hD0.trans (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hlane_diff i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).1 (hR_nn i))
      have hS1 : 0 ≤ ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + 2 * s) - e i) * R i := by
        rw [hD1_eq] at hD1
        exact hD1.trans (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hlane_diff i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).2 (hR_nn i))
      have hnn : 0 ≤ evalReal e u - evalReal e (Function.update u er 0) := by
        rw [hdiff_eval]
        exact mul_nonneg hu_er.1 (add_nonneg (mul_nonneg (by linarith) h1uer) (mul_nonneg hS1 hu_er.1))
      linarith
    · simp only [↓reduceIte] at hdiff_eval ⊢
      have hS0 : 0 ≤ ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e (i + s) - e (i + 2 * s)) * R i := by
        rw [hD0_eq] at hD0
        exact hD0.trans (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hlane_diff i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).1 (hR_nn i))
      have hS1 : 0 ≤ ∑ i ∈ (Finset.range N3).filter (fun i => dig er.val i = 0), (e i - e (i + 2 * s)) * R i := by
        rw [hD1_eq] at hD1
        exact hD1.trans (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hlane_diff i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2).2 (hR_nn i))
      have hnn : 0 ≤ evalReal e u - evalReal e (Function.update u er 1) := by
        rw [hdiff_eval]
        exact mul_nonneg h1uer (add_nonneg (mul_nonneg hS1 h1uer) (mul_nonneg (by linarith) hu_er.1))
      linarith

def applyBnd : List (Idx × Bool) → (Fin 10 → ℝ) → (Fin 10 → ℝ)
  | [], u => u
  | (er, bv) :: rest, u => applyBnd rest (Function.update u er (if bv then 1 else 0))

lemma applyBnd_unit : ∀ (bnd : List (Idx × Bool)) {u : Fin 10 → ℝ},
    (∀ j, 0 ≤ u j ∧ u j ≤ 1) → ∀ j, 0 ≤ applyBnd bnd u j ∧ applyBnd bnd u j ≤ 1
  | [], _, hu, j => hu j
  | (er, bv) :: rest, u, hu, j => by
    apply applyBnd_unit rest
    intro k; by_cases hk : k = er
    · subst hk; cases bv <;> simp
    · simp [hk, hu k]

lemma applyBnd_mem : ∀ (bnd : List (Idx × Bool)), (bnd.map Prod.fst).Nodup →
    ∀ (u : Fin 10 → ℝ) (p : Idx × Bool), p ∈ bnd →
      applyBnd bnd u p.1 = if p.2 then 1 else 0
  | [], _, _, _, hp => nomatch hp
  | (er, bv) :: rest, hnd, u, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [applyBnd]
    rcases List.mem_cons.mp hp with rfl | hrest
    · -- er is not in rest.map Prod.fst, so applyBnd rest doesn't touch er!
      have hnot : ∀ q ∈ rest, q.1 ≠ er := fun q hq heq => hnd.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
      have hfix : ∀ (l : List (Idx × Bool)) (v : Fin 10 → ℝ), (∀ q ∈ l, q.1 ≠ er) →
          applyBnd l v er = v er := by
        intro l; induction l with
        | nil => intro v _; rfl
        | cons q qs ih =>
          intro v hq; simp only [applyBnd]
          rw [ih _ (fun r hr => hq r (List.mem_cons_of_mem _ hr))]
          exact Function.update_of_ne (hq q (List.mem_cons_self)).symm _ _
      rw [hfix rest _ hnot, Function.update_self]
    · exact applyBnd_mem rest hnd.2 _ p hrest

private lemma applyBnd_not_mem (er : Idx) : ∀ (l : List (Idx × Bool)) (v : Fin 10 → ℝ),
    er ∉ l.map Prod.fst → applyBnd l v er = v er
  | [], _, _ => rfl
  | (e, b) :: rest, v, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [applyBnd]
    rw [applyBnd_not_mem er rest _ hnot.2, Function.update_of_ne hnot.1]

lemma tanLoop_sound : ∀ (err : ℕ) (bnd : List (Idx × Bool)) (masks : List ℕ) (B : ℕ)
    (e : ℕ → ℝ) (loE hiE : ℝ),
    (bnd.map Prod.fst).Nodup →
    (∀ i ≥ N3, lane B i = 0) →
    (∀ i < N3, 3 * 2 ^ 26 ≤ lane B i ∧ lane B i ≤ 2 ^ 28 + 10000000) →
    (∀ i < N3, e i - loE ≤ (lane B i : ℝ) - (BIAS : ℝ) ∧
      (lane B i : ℝ) - (BIAS : ℝ) ≤ e i + hiE) →
    loE + hiE ≤ (err : ℝ) →
    err < 2 ^ 25 →
    tanLoop err bnd masks B = true →
    ∀ u : Fin 10 → ℝ, (∀ j, 0 ≤ u j ∧ u j ≤ 1) →
      evalReal e (applyBnd bnd u) ≤ evalReal e u
  | _, [], [], _, _, _, _, _, _, _, _, _, _, _, _, _ => le_refl _
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [tanLoop] at h
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [tanLoop] at h
  | err, (er, bv) :: rest, sm :: sms, B, e, loE, hiE, hnd, hBz, hBr, hBa, hsum, hlt, hloop, u, hu => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [tanLoop, Bool.and_eq_true] at hloop
    obtain ⟨hstep, hrest⟩ := hloop
    obtain ⟨hBz', hBr', hBa', hle_step⟩ :=
      tanCheckStep_sound hBz hBr hBa hsum hlt hstep
    let u' := Function.update u er (if bv then 1 else 0)
    have hu' : ∀ j, 0 ≤ u' j ∧ u' j ≤ 1 := fun j => by
      by_cases hj : j = er
      · subst hj; cases bv <;> simp [u']
      · simp [u', hj, hu j]
    have hrest_le := tanLoop_sound err rest sms (tanCheckStep B er bv err sm).2
      (exactRestrict er bv e) loE hiE hnd.2 hBz' hBr' hBa' hsum hlt hrest u' hu'
    rw [evalReal_exactRestrict, evalReal_exactRestrict] at hrest_le
    have hupd_id1 : Function.update u' er (if bv then 1 else 0) = u' := Function.update_idem _ _ _
    have hupd_id2 : Function.update (applyBnd rest u') er (if bv then 1 else 0) = applyBnd rest u' := by
      apply Function.update_eq_self_iff.mpr
      rw [applyBnd_not_mem er rest u' hnd.1]; simp [u']
    rw [hupd_id1, hupd_id2] at hrest_le
    exact hrest_le.trans (hle_step u hu)

/-! ### 5.4 Box Point Map & `leafTan_sound` -/

def boxPoint (B : DBox) (u : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun k => loBox B k + u k / (2 : ℝ) ^ (B k).2

lemma boxPoint_root (u : Fin 10 → ℝ) : boxPoint rootBox u = u := by
  funext k; simp [boxPoint, loBox, rootBox]

lemma boxPoint_localCoord (B : DBox) (q : Fin 10 → ℝ) :
    boxPoint B (localCoord B q) = q := by
  funext k
  have h2ne : (2 : ℝ) ^ (B k).2 ≠ 0 := by positivity
  simp only [boxPoint, localCoord]
  rw [mul_div_cancel_right₀ _ h2ne]; ring

lemma boxPoint_half (B : DBox) (k : Idx) (right : Bool) (u : Fin 10 → ℝ) :
    boxPoint (boxHalf B k right) u = boxPoint B (halfSub k right u) := by
  funext j
  by_cases hj : j = k
  · subst hj
    cases right <;> simp [boxPoint, boxHalf, loBox, halfSub, pow_succ] <;> ring
  · simp [boxPoint, boxHalf, loBox, halfSub, hj]

lemma boxPoint_unit {B : DBox} (hv : BoxValid B) {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    ∀ j, 0 ≤ boxPoint B u j ∧ boxPoint B u j ≤ 1 := by
  intro j
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (B j).2 := by positivity
  have hle : ((B j).1 : ℝ) + 1 ≤ (2 : ℝ) ^ (B j).2 := by exact_mod_cast hv j
  unfold boxPoint loBox
  constructor
  · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) h2pos.le) (div_nonneg (hu j).1 h2pos.le)
  · rw [← add_div, div_le_one h2pos]; linarith [(hu j).2]

lemma boxPoint_onFace {B : DBox} {bnd : List (Idx × Bool)} (hface : boxOnFace B bnd = true)
    {u : Fin 10 → ℝ} (hu : ∀ p ∈ bnd, u p.1 = if p.2 then 1 else 0) :
    ∀ p ∈ bnd, boxPoint B u p.1 = if p.2 then 1 else 0 := by
  intro p hp
  have h1 := List.all_eq_true.mp hface p hp
  have h2 := hu p hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (B p.1).2 := by positivity
  unfold boxPoint loBox
  cases hp2 : p.2
  · simp only [hp2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1 h2 ⊢
    rw [h1, h2]; simp
  · simp only [hp2, ↓reduceIte, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at h1 h2 ⊢
    rw [h2, ← add_div]
    have hr : ((B p.1).1 : ℝ) + 1 = (2 : ℝ) ^ (B p.1).2 := by exact_mod_cast h1
    rw [hr, div_self h2pos.ne']

private lemma checkFace_bnd_nodup {H T : ℕ} {f : K3K2Face} (hf : checkFace H T f = true) :
    (f.bnd.reverse.map Prod.fst).Nodup := by
  unfold checkFace at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  have haxes_len : (f.bnd.map Prod.fst ++ [f.p1, f.p2, f.p3, f.q]).length = 10 := by
    simp [hf.1.1]
  have hnd := (axes_cover_all haxes_len hf.1.2).1
  have h1 : (f.bnd.map Prod.fst).Nodup := (List.nodup_append.mp hnd).1
  rw [List.map_reverse, List.nodup_reverse]; exact h1

lemma leafTan_sound {H T : ℕ} {w : ℝ} {B : DBox} {depth P Hml Tml : ℕ}
    {cP cH cT : ℕ → ℝ} {f : K3K2Face} {masks : List ℕ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hlo : Vlo < w) (hhi : w < Vhi)
    (hfchk : checkFace H T f = true)
    (hv : BoxValid B)
    (hPzero : ∀ i ≥ N3, lane P i = 0) (hPbound : ∀ i, lane P i ≤ SCALE)
    (hHzero : ∀ z ≥ N2, lane Hml z = 0) (hHbound : ∀ z, lane Hml z ≤ SCALE)
    (hTzero : ∀ z ≥ N2, lane Tml z = 0) (hTbound : ∀ z, lane Tml z ≤ SCALE)
    (hPapp : ∀ i < N3, cP i ≤ (lane P i : ℝ) ∧ (lane P i : ℝ) ≤ cP i + (depth : ℝ))
    (hHapp : ∀ z < N2, cH z ≤ (lane Hml z : ℝ) ∧ (lane Hml z : ℝ) ≤ cH z + (depth : ℝ))
    (hTapp : ∀ z < N2, cT z ≤ (lane Tml z : ℝ) ∧ (lane Tml z : ℝ) ≤ cT z + (depth : ℝ))
    (hPev : ∀ u : Fin 10 → ℝ, evalReal cP u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u))
    (hHev : ∀ u : Fin 10 → ℝ, evalMLReal cH u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u))
    (hTev : ∀ u : Fin 10 → ℝ, evalMLReal cT u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B u))
    (hchk : leafTanCheck B depth P Hml Tml f masks = true)
    {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) ≤
      w * (maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) := by
  unfold leafTanCheck at hchk
  set err := depth + depth / 7 + 66
  set n := f.bnd.length
  dsimp only at hchk
  split at hchk
  · cases hchk
  · next hbad =>
    simp only [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, not_or] at hbad
    have hface : boxOnFace B f.bnd = true := Bool.eq_true_of_not_eq_false hbad.1.1
    have herr_lt : err < 2 ^ 25 := by have := hbad.1.2; simp [Nat.shiftLeft_eq] at this; omega
    -- Lift Hml + Tml!
    have hHT_ltW : ∀ z, lane Hml z + lane Tml z < 2 ^ W := fun z => by
      have := hHbound z; have := hTbound z; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
    have hHT_lane : ∀ z, lane (Hml + Tml) z = lane Hml z + lane Tml z := lane_add_of_bound hHT_ltW
    have hHT_zero : ∀ z ≥ 2 ^ 10, lane (Hml + Tml) z = 0 := fun z hz => by
      rw [hHT_lane, hHzero z (by simpa [N2] using hz), hTzero z (by simpa [N2] using hz)]
    have hHT_bound : ∀ z, lane (Hml + Tml) z ≤ 2 ^ 27 := fun z => by
      rw [hHT_lane]; have := hHbound z; have := hTbound z; rw [SCALE_eq] at *; omega
    have hHT_app : ∀ z < 2 ^ 10, (cH z + cT z) ≤ (lane (Hml + Tml) z : ℝ) ∧
        (lane (Hml + Tml) z : ℝ) ≤ (cH z + cT z) + (2 * (depth : ℝ)) := fun z hz => by
      have hzN : z < N2 := by simpa [N2] using hz
      have h1 := hHapp z hzN; have h2 := hTapp z hzN
      rw [hHT_lane, Nat.cast_add]; constructor <;> linarith
    set S3 := lift3 (Hml + Tml)
    have hL3 := lift3Aux_sound 10 (le_refl 10) (Hml + Tml) (fun z => cH z + cT z) (2 * (depth : ℝ))
      (by positivity) hHT_zero hHT_bound hHT_app
    have hS3_zero : ∀ i ≥ N3, lane S3 i = 0 := hL3.1
    have hS3_bound : ∀ i, lane S3 i ≤ 2 ^ 27 := hL3.2.1
    have hS3_app : ∀ i < N3, exactLift3 (fun z => cH z + cT z) i ≤ (lane S3 i : ℝ) ∧
        (lane S3 i : ℝ) ≤ exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + 10) := fun i hi => by
      have h := hL3.2.2 i hi
      change exactLift3 (fun z => cH z + cT z) i ≤ (lane S3 i : ℝ) ∧
        (lane S3 i : ℝ) ≤ exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + (10 : ℕ)) at h
      simpa using h
    -- Helper for v4 ∈ {5, 7}
    have hnd := checkFace_bnd_nodup hfchk
    have hrun : ∀ (v4 : ℕ) (hv4 : v4 ≤ 7) (ms : List ℕ),
        tanLoop err f.bnd.reverse ms ((ALL_BIAS + mulVFloor v4 S3) - P) = true →
        let vR : ℝ := ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ)
        let eV : ℕ → ℝ := fun i => vR * exactLift3 (fun z => cH z + cT z) i - cP i
        evalReal eV (applyBnd f.bnd.reverse u) ≤ evalReal eV u := by
      intro v4 hv4 ms hloop vR eV
      have hmv := mulVFloor_sound hv4 hS3_bound
      have hbias : ∀ i, lane ALL_BIAS i = if i < N3 then BIAS else 0 :=
        lane_buildAll (by unfold BIAS; rw [two_pow_W_eq]; decide)
      have hadd_ltW : ∀ i, lane ALL_BIAS i + lane (mulVFloor v4 S3) i < 2 ^ W := fun i => by
        rw [hbias]; have := hmv.2.1 i; split_ifs
        · unfold BIAS; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
      have hadd_lane : ∀ i, lane (ALL_BIAS + mulVFloor v4 S3) i =
          if i < N3 then BIAS + lane (mulVFloor v4 S3) i else 0 := fun i => by
        rw [lane_add_of_bound hadd_ltW, hbias]
        by_cases hi : i < N3
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi, hmv.1 i (by omega)]
      have hB_sub := (lane_sub_of_le_aux N3 (ALL_BIAS + mulVFloor v4 S3) P
        (fun i hi => by rw [hadd_lane, if_neg (by omega)])
        hPzero
        (fun i => by
          rw [hadd_lane]; by_cases hi : i < N3
          · rw [if_pos hi]; have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
          · rw [if_neg hi, hPzero i (by omega)])).2
      have hB_lane : ∀ i, lane ((ALL_BIAS + mulVFloor v4 S3) - P) i =
          if i < N3 then BIAS + lane (mulVFloor v4 S3) i - lane P i else 0 := fun i => by
        rw [hB_sub i, hadd_lane]
        by_cases hi : i < N3
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi, hPzero i (by omega)]
      have hBz : ∀ i ≥ N3, lane ((ALL_BIAS + mulVFloor v4 S3) - P) i = 0 := fun i hi => by
        rw [hB_lane, if_neg (by omega)]
      have hBr : ∀ i < N3, 3 * 2 ^ 26 ≤ lane ((ALL_BIAS + mulVFloor v4 S3) - P) i ∧
          lane ((ALL_BIAS + mulVFloor v4 S3) - P) i ≤ 2 ^ 28 + 10000000 := fun i hi => by
        rw [hB_lane, if_pos hi]
        have := hPbound i; have := hmv.2.1 i; rw [SCALE_eq] at *; unfold BIAS; omega
      have hvR_nn : 0 ≤ vR := by dsimp only [vR]; positivity
      have hvR_lt : vR ≤ 1 / 14 := by
        dsimp only [vR]
        have h1 : (1166832 + v4 : ℕ) ≤ 1166839 := by omega
        have h2 : ((1166832 + v4 : ℕ) : ℝ) ≤ 1166839 := by exact_mod_cast h1
        linarith
      have hBa : ∀ i < N3, eV i - ((depth : ℝ) + 64) ≤
          (lane ((ALL_BIAS + mulVFloor v4 S3) - P) i : ℝ) - (BIAS : ℝ) ∧
          (lane ((ALL_BIAS + mulVFloor v4 S3) - P) i : ℝ) - (BIAS : ℝ) ≤
          eV i + (((depth / 7 : ℕ) : ℝ) + 2) := by
        intro i hi
        rw [hB_lane, if_pos hi]
        have hleP : lane P i ≤ BIAS + lane (mulVFloor v4 S3) i := by
          have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
        rw [Nat.cast_sub hleP, Nat.cast_add]
        have hmv_i := hmv.2.2 i hi; dsimp only at hmv_i; dsimp only [vR] at *
        have hS_i := hS3_app i hi
        have hP_i := hPapp i hi
        have hdiv7 : (depth : ℝ) ≤ 7 * ((depth / 7 : ℕ) : ℝ) + 6 := by
          have : depth ≤ 7 * (depth / 7) + 6 := by omega
          exact_mod_cast this
        have hve : vR * (2 * (depth : ℝ) + 10) ≤ ((depth / 7 : ℕ) : ℝ) + 2 := by
          have h1 : vR * (2 * (depth : ℝ) + 10) ≤ (1 / 14) * (2 * (depth : ℝ) + 10) :=
            mul_le_mul_of_nonneg_right hvR_lt (by positivity)
          linarith
        dsimp only [eV, vR] at hve ⊢
        constructor
        · have : ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * exactLift3 (fun z => cH z + cT z) i ≤
              ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (lane S3 i : ℝ) :=
            mul_le_mul_of_nonneg_left hS_i.1 hvR_nn
          linarith
        · have : ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (lane S3 i : ℝ) ≤
              ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + 10)) :=
            mul_le_mul_of_nonneg_left hS_i.2 hvR_nn
          linarith
      have hsum_err : ((depth : ℝ) + 64) + (((depth / 7 : ℕ) : ℝ) + 2) ≤ (err : ℝ) := by
        dsimp only [err]; push_cast; linarith
      exact tanLoop_sound err f.bnd.reverse ms _ eV ((depth : ℝ) + 64) (((depth / 7 : ℕ) : ℝ) + 2)
        hnd hBz hBr hBa hsum_err herr_lt hloop u hu
    -- Evaluate eV at u and at u_bnd = applyBnd f.bnd.reverse u!
    set u_bnd := applyBnd f.bnd.reverse u
    have heval_e : ∀ (v : ℝ) (x : Fin 10 → ℝ),
        evalReal (fun i => v * exactLift3 (fun z => cH z + cT z) i - cP i) x =
          (SCALE : ℝ) * (v * (maskAvg 10 H (boxPoint B x) + maskAvg 10 T (boxPoint B x)) -
            maskAvg 10 H (boxPoint B x) * maskAvg 10 T (boxPoint B x)) := by
      intro v x
      rw [evalReal_sub, evalReal_scale, evalReal_exactLift3, evalMLReal_add, hHev x, hTev x, hPev x]
      ring
    have h5 := hrun 5 (by decide) (masks.take n) hchk.1
    have h7 := hrun 7 (by decide) (masks.drop n) hchk.2
    have hv5 : (((1166832 + 5 : ℕ) : ℝ) / (2 ^ 24 : ℝ)) = vLoR := by unfold vLoR; norm_num
    have hv7 : (((1166832 + 7 : ℕ) : ℝ) / (2 ^ 24 : ℝ)) = vHiR := by unfold vHiR; norm_num
    dsimp only at h5 h7
    rw [heval_e, heval_e, hv5] at h5
    rw [heval_e, heval_e, hv7] at h7
    have hSpos : (0 : ℝ) < (SCALE : ℝ) := by rw [SCALE_eq]; norm_num
    have hdiff5 : 0 ≤ vLoR * ((maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) -
        (maskAvg 10 H (boxPoint B u_bnd) + maskAvg 10 T (boxPoint B u_bnd))) -
        (maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) -
         maskAvg 10 H (boxPoint B u_bnd) * maskAvg 10 T (boxPoint B u_bnd)) := by
      nlinarith
    have hdiff7 : 0 ≤ vHiR * ((maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) -
        (maskAvg 10 H (boxPoint B u_bnd) + maskAvg 10 T (boxPoint B u_bnd))) -
        (maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) -
         maskAvg 10 H (boxPoint B u_bnd) * maskAvg 10 T (boxPoint B u_bnd)) := by
      nlinarith
    have hdiff_w := affine_nonneg_of_endpoints (vLoR_lt_w hlo).le (w_lt_vHiR hhi).le hdiff5 hdiff7
    -- Now prove nonnegativity at the face point `boxPoint B u_bnd` via `checkFace_sound`!
    have hu_bnd_unit : ∀ j, 0 ≤ u_bnd j ∧ u_bnd j ≤ 1 := applyBnd_unit f.bnd.reverse hu
    have hq_bnd_unit : ∀ j, 0 ≤ boxPoint B u_bnd j ∧ boxPoint B u_bnd j ≤ 1 :=
      boxPoint_unit hv hu_bnd_unit
    have hu_bnd_face : ∀ p ∈ f.bnd, u_bnd p.1 = if p.2 then 1 else 0 := fun p hp =>
      applyBnd_mem f.bnd.reverse hnd u p (List.mem_reverse.mpr hp)
    have hq_bnd_face : ∀ p ∈ f.bnd, boxPoint B u_bnd p.1 = if p.2 then 1 else 0 :=
      boxPoint_onFace hface hu_bnd_face
    have hface_le := checkFace_sound hw hfchk hq_bnd_unit hq_bnd_face
    linarith

/-! ### 5.5 Main Dyadic Box-Tree Soundness & `swar_impossible` -/

private lemma maskAvg_nonneg {M : ℕ} {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    0 ≤ maskAvg 10 M u := by
  unfold maskAvg
  apply Finset.sum_nonneg; intro z _
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact B2n_nonneg 10 z hu

lemma checkTree_sound {H T : ℕ} {w : ℝ} (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (hw : IsGreatest (groupPairsValues 2) w) (hlo : Vlo < w) (hhi : w < Vhi)
    (hfaces : faces.all (checkFace H T) = true)
    (q : Fin 10 → ℝ) (hords : ∀ p ∈ ords, q p.1 ≤ q p.2) :
    ∀ (tr : SWARTree) (B : DBox) (depth P Hml Tml : ℕ) (cP cH cT : ℕ → ℝ),
      BoxValid B → InBox B q →
      (∀ i ≥ N3, lane P i = 0) → (∀ i, lane P i ≤ SCALE) →
      (∀ z ≥ N2, lane Hml z = 0) → (∀ z, lane Hml z ≤ SCALE) →
      (∀ z ≥ N2, lane Tml z = 0) → (∀ z, lane Tml z ≤ SCALE) →
      (∀ i < N3, cP i ≤ (lane P i : ℝ) ∧ (lane P i : ℝ) ≤ cP i + (depth : ℝ)) →
      (∀ z < N2, cH z ≤ (lane Hml z : ℝ) ∧ (lane Hml z : ℝ) ≤ cH z + (depth : ℝ)) →
      (∀ z < N2, cT z ≤ (lane Tml z : ℝ) ∧ (lane Tml z : ℝ) ≤ cT z + (depth : ℝ)) →
      (∀ u : Fin 10 → ℝ, evalReal cP u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u)) →
      (∀ u : Fin 10 → ℝ, evalMLReal cH u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u)) →
      (∀ u : Fin 10 → ℝ, evalMLReal cT u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B u)) →
      checkTree ords faces B depth P Hml Tml tr = true →
      maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q) := by
  intro tr
  induction tr with
  | pruneOrd u l =>
    intro B _ _ _ _ _ _ _ hv hq _ _ _ _ _ _ _ _ _ _ _ _ hchk
    simp only [checkTree, Bool.and_eq_true, hasOrd, List.any_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨p, hp, rfl, rfl⟩, hdead⟩ := hchk
    exact (ordDead_sound hv hq hdead (hords p hp)).elim
  | leafLin uNum =>
    intro B _ _ Hml Tml _ cH cT hv hq _ _ _ hHb _ hTb _ hHapp hTapp _ hHev hTev hchk
    have hu := localCoord_unit hq
    have hq_eq := boxPoint_localCoord B q
    have hq_unit : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := by rw [← hq_eq]; exact boxPoint_unit hv hu
    have hH_le : (SCALE : ℝ) * maskAvg 10 H q ≤ evalML Hml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hHev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hHapp z hz).1
    have hT_le : (SCALE : ℝ) * maskAvg 10 T q ≤ evalML Tml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hTev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hTapp z hz).1
    have hH0 := maskAvg_nonneg (M := H) hq_unit
    have hT0 := maskAvg_nonneg (M := T) hq_unit
    have h1 := leafLin_sound hu hH0 hT0 hHb hTb hH_le hT_le hchk
    have hw_gt := vLoR_lt_w hlo
    nlinarith
  | leafHT m swap sm =>
    intro B _ P Hml Tml cP cH cT hv hq hPz hPb _ hHb _ hTb hPapp hHapp hTapp hPev hHev hTev hchk
    have hu := localCoord_unit hq
    have hq_eq := boxPoint_localCoord B q
    have hq_unit : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := by rw [← hq_eq]; exact boxPoint_unit hv hu
    have hHT_le : (SCALE : ℝ) * (maskAvg 10 H q * maskAvg 10 T q) ≤ evalP P (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← mul_assoc, ← hPev (localCoord B q)]
      exact evalReal_mono hu fun i hi => (hPapp i hi).1
    have hH_le : (SCALE : ℝ) * maskAvg 10 H q ≤ evalML Hml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hHev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hHapp z hz).1
    have hT_le : (SCALE : ℝ) * maskAvg 10 T q ≤ evalML Tml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hTev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hTapp z hz).1
    have hH0 := maskAvg_nonneg (M := H) hq_unit
    have hT0 := maskAvg_nonneg (M := T) hq_unit
    have h1 := leafHT_sound hu hH0 hT0 hPz hPb hHb hTb hHT_le hH_le hT_le hchk
    have hw_gt := vLoR_lt_w hlo
    nlinarith
  | leafTan fi masks =>
    intro B depth P Hml Tml cP cH cT hv hq hPz hPb hHz hHb hTz hTb hPapp hHapp hTapp hPev hHev hTev hchk
    simp only [checkTree] at hchk
    cases hget : faces[fi]? with
    | none => simp [hget] at hchk
    | some f =>
      simp only [hget] at hchk
      have hfchk : checkFace H T f = true :=
        List.all_eq_true.mp hfaces f (List.mem_of_getElem? hget)
      have hres := leafTan_sound hw hlo hhi hfchk hv hPz hPb hHz hHb hTz hTb
        hPapp hHapp hTapp hPev hHev hTev hchk (localCoord_unit hq)
      rwa [boxPoint_localCoord B q] at hres
  | split k left right ihL ihR =>
    intro B depth P Hml Tml cP cH cT hv hq hPz hPb hHz hHb hTz hTb hPapp hHapp hTapp hPev hHev hTev hchk
    have heq : checkTree ords faces B depth P Hml Tml (.split k left right) =
        (checkChild ords faces B depth P Hml Tml k false left &&
         checkChild ords faces B depth P Hml Tml k true right) := by
      cases left <;> cases right <;> rfl
    rw [heq, Bool.and_eq_true] at hchk
    have hstep_child : ∀ (dir : Bool) (child : SWARTree),
        (∀ (B' : DBox) (depth' P' Hml' Tml' : ℕ) (cP' cH' cT' : ℕ → ℝ),
          BoxValid B' → InBox B' q →
          (∀ i ≥ N3, lane P' i = 0) → (∀ i, lane P' i ≤ SCALE) →
          (∀ z ≥ N2, lane Hml' z = 0) → (∀ z, lane Hml' z ≤ SCALE) →
          (∀ z ≥ N2, lane Tml' z = 0) → (∀ z, lane Tml' z ≤ SCALE) →
          (∀ i < N3, cP' i ≤ (lane P' i : ℝ) ∧ (lane P' i : ℝ) ≤ cP' i + (depth' : ℝ)) →
          (∀ z < N2, cH' z ≤ (lane Hml' z : ℝ) ∧ (lane Hml' z : ℝ) ≤ cH' z + (depth' : ℝ)) →
          (∀ z < N2, cT' z ≤ (lane Tml' z : ℝ) ∧ (lane Tml' z : ℝ) ≤ cT' z + (depth' : ℝ)) →
          (∀ u : Fin 10 → ℝ, evalReal cP' u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B' u) * maskAvg 10 T (boxPoint B' u)) →
          (∀ u : Fin 10 → ℝ, evalMLReal cH' u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B' u)) →
          (∀ u : Fin 10 → ℝ, evalMLReal cT' u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B' u)) →
          checkTree ords faces B' depth' P' Hml' Tml' child = true →
          maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q)) →
        InBox (boxHalf B k dir) q →
        checkChild ords faces B depth P Hml Tml k dir child = true →
        maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q) := by
      intro dir child ihC hq' hc
      have hv' := boxHalf_valid hv k dir
      have hP_sp := splitHalf_sound k dir hPb
      have hH_sp := splitML_sound k dir hHb
      have hT_sp := splitML_sound k dir hTb
      have hcast : ((depth + 1 : ℕ) : ℝ) = (depth : ℝ) + 1 := by push_cast; ring
      have hcheck_eq : checkTree ords faces (boxHalf B k dir) (depth + 1)
          (splitHalf (getAx k.val) dir P) (splitML (getAx2 k.val) dir Hml) (splitML (getAx2 k.val) dir Tml) child = true := by
        cases child <;> exact hc
      exact ihC (boxHalf B k dir) (depth + 1)
        (splitHalf (getAx k.val) dir P) (splitML (getAx2 k.val) dir Hml) (splitML (getAx2 k.val) dir Tml)
        (exactSplit k dir cP) (exactSplitML k dir cH) (exactSplitML k dir cT)
        hv' hq' hP_sp.1 hP_sp.2.1 hH_sp.1 hH_sp.2.1 hT_sp.1 hT_sp.2.1
        (fun i hi => by rw [hcast]; exact splitHalf_exact_lanes k dir hPb hPapp i hi)
        (fun z hz => by rw [hcast]; exact splitML_exact_lanes k dir hHb hHapp z hz)
        (fun z hz => by rw [hcast]; exact splitML_exact_lanes k dir hTb hTapp z hz)
        (fun u => by rw [evalReal_exactSplit, hPev, boxPoint_half])
        (fun u => by rw [evalMLReal_exactSplitML, hHev, boxPoint_half])
        (fun u => by rw [evalMLReal_exactSplitML, hTev, boxPoint_half])
        hcheck_eq
    rcases boxHalf_split hv hq k with ⟨hqL, _⟩ | ⟨hqR, _⟩
    · exact hstep_child false left ihL hqL hchk.1
    · exact hstep_child true right ihR hqR hchk.2

theorem swar_bound {H T : ℕ} {w : ℝ} {ords : List (Idx × Idx)} {faces : List K3K2Face}
    {tr : SWARTree}
    (hw : IsGreatest (groupPairsValues 2) w) (hlo : Vlo < w) (hhi : w < Vhi)
    (hfaces : faces.all (checkFace H T) = true)
    (hchk : checkSWAR H T ords faces tr = true)
    (q : Idx → I)
    (hords : ∀ p ∈ ords, (q p.1 : ℝ) ≤ (q p.2 : ℝ)) :
    Bundles.avg q (Bundles.ind ∘ read H) * Bundles.avg q (Bundles.ind ∘ read T) ≤
      w * (Bundles.avg q (Bundles.ind ∘ read H) + Bundles.avg q (Bundles.ind ∘ read T)) := by
  let qR : Fin 10 → ℝ := fun k => (q k : ℝ)
  have hrootV : BoxValid rootBox := fun _ => by unfold rootBox; decide
  have hrootIn : InBox rootBox qR := fun k => by
    unfold loBox hiBox rootBox; simp [qR, (q k).property.1, (q k).property.2]
  obtain ⟨hz, hb, _, hev⟩ := mulMask_sound 10 (le_refl 10) H T
  have hres := checkTree_sound ords faces hw hlo hhi hfaces qR hords tr rootBox 0
    (mulMask 10 H T) (initML H) (initML T)
    (fun i => (lane (mulMask 10 H T) i : ℝ))
    (fun z => (lane (initML H) z : ℝ))
    (fun z => (lane (initML T) z : ℝ))
    hrootV hrootIn hz hb
    (fun z hz => lane_initML_zero H hz) (lane_initML_le H)
    (fun z hz => lane_initML_zero T hz) (lane_initML_le T)
    (fun i _ => ⟨le_refl _, by simp⟩)
    (fun z _ => ⟨le_refl _, by simp⟩)
    (fun z _ => ⟨le_refl _, by simp⟩)
    (fun u => by rw [boxPoint_root, ← evalP_eq_evalReal, evalP_eq_evalPn, hev u])
    (fun u => by rw [boxPoint_root]; exact evalML_initML H u)
    (fun u => by rw [boxPoint_root]; exact evalML_initML T u)
    hchk
  rwa [maskAvg_eq_avg H q, maskAvg_eq_avg T q] at hres

private lemma min_le_of_mul_le {a H T w : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hw : 0 ≤ w)
    (h : H * T ≤ w * (H + T)) : min (a * H) ((1 - a) * T) ≤ w := by
  rcases eq_or_lt_of_le (add_nonneg hH hT) with hzero | hpos
  · have hH0 : H = 0 := by linarith
    have hT0 : T = 0 := by linarith
    rw [hH0, hT0]; simp [hw]
  · set m := min (a * H) ((1 - a) * T)
    have h1 : m * T ≤ a * H * T := by
      have : m ≤ a * H := min_le_left _ _
      exact mul_le_mul_of_nonneg_right this hT
    have h2 : m * H ≤ (1 - a) * T * H := by
      have : m ≤ (1 - a) * T := min_le_right _ _
      exact mul_le_mul_of_nonneg_right this hH
    have h3 : m * (H + T) ≤ w * (H + T) := by linarith
    exact le_of_mul_le_mul_right h3 hpos

theorem swar_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {U : Tuple}
    {symOrds : List (Idx × Idx)} {ord9Steps : List Ord9Step}
    {faces : List K3K2Face} {tr : SWARTree}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten U)
    (hdom : ∀ q : Idx → I, ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)) =
        Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows true)) ∧
      Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false)) =
        Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows false)) ∧
      ∀ s ∈ symOrds, (q' s.1 : ℝ) ≤ q' s.2)
    (hord9 : ord9Steps.all (checkOrd9 U) = true)
    (hfaces : faces.all (checkFace (assemble ten U.rows true) (assemble ten U.rows false)) = true)
    (htree : checkSWAR (assemble ten U.rows true) (assemble ten U.rows false)
      (symOrds ++ ord9Steps.map fun s => (s.u, s.l)) faces tr = true) :
    False := by
  obtain ⟨v, hv, hlo, hhi⟩ := threshold_interval
  have hv_lt : v < value 7 := (seven_lower hv.1).lt_of_ne fun heq => hn (heq ▸ hv)
  obtain ⟨q, a, hpay0⟩ := DenseFive.pay (decoded ht hr) hp
  rw [ht.balancedH, ht.balancedT, min_self] at hpay0
  obtain ⟨q', hH_eq, hT_eq, hsym⟩ := hdom q
  have hpay : value 7 ≤ min ((a : ℝ) * Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)))
      ((1 - (a : ℝ)) * Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false))) := by
    rwa [hH_eq, hT_eq]
  have hords : ∀ s ∈ symOrds ++ ord9Steps.map (fun s => (s.u, s.l)), (q' s.1 : ℝ) ≤ q' s.2 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hsym s h1
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp h2
      exact order9_sound ht hn h11 hpay (List.all_eq_true.mp hord9 st hst)
  have hmul := swar_bound hv hlo hhi hfaces htree q' hords
  have hq'_unit : ∀ j, 0 ≤ (q' j : ℝ) ∧ (q' j : ℝ) ≤ 1 := fun j => (q' j).property
  have hH0 : 0 ≤ Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)) := by
    rw [← maskAvg_eq_avg]; exact maskAvg_nonneg hq'_unit
  have hT0 : 0 ≤ Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false)) := by
    rw [← maskAvg_eq_avg]; exact maskAvg_nonneg hq'_unit
  have hv0 : 0 ≤ v := (vLoR_pos.trans (vLoR_lt_w hlo)).le
  have hmin := min_le_of_mul_le (a := (a : ℝ)) hH0 hT0 hv0 hmul
  linarith

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWAR
