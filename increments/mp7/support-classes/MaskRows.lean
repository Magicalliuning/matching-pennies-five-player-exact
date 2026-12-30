import MaskSample

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Profile (Entry Rows Seq key)
set_option exponentiation.threshold 1100
def lift : {d : ℕ} → (Fin d → Idx) → ℕ → ℕ → ℕ → ℕ
  | 0, _, m, off, _ => if m.testBit off then topBits else 0
  | d+1, v, m, off, u =>
    let lo := lift (d:=d) (fun i => v i.succ) m off (2*u)
    let hi := lift (d:=d) (fun i => v i.succ) m (off+u) (2*u)
    (lo &&& zeros (v 0)) ||| (hi &&& neg (zeros (v 0)))

lemma lift_bit {d : ℕ} (v : Fin d → Idx) (m off u : ℕ) (x : X) :
    read (lift v m off u) x = m.testBit (off + u*key (x ∘ v)) := by
  induction d generalizing off u with
  | zero =>
    cases h : m.testBit off
    · simp [lift,h,key,read]
    simp [lift,key,h,read_top]
  | succ d ih =>
    rw [lift,read_or,read_and,read_and,read_zero,read_one,key]
    simp only [Function.comp_apply]
    rcases (show x (v 0)=false ∨ x (v 0)=true by cases x (v 0) <;> simp) with h|h
    · simp only [h,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.or_false,zero_add]
      rw [ih]
      simp only [Function.comp_def]
      congr 1
      ring
    simp only [h,↓reduceIte,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_or]
    rw [ih]
    simp only [Function.comp_def]
    congr 1
    ring

def expand {d : ℕ} (v : Fin d → Idx) (m : ℕ) := lift v m 0 1

lemma expand_bit {d : ℕ} (v : Fin d → Idx) (m : ℕ) (x : X) :
    read (expand v m) x=m.testBit (key (x ∘ v)) := by rw [expand,lift_bit,one_mul,zero_add]

structure Layout where
  d : Fin 5 → ℕ
  pos : (i : Fin 5) → Fin (d i) → Idx
  live : Idx → Bool

def nine : Layout where
  d := ![3,3,4,4,4]
  pos := fun i => match i with
    | 0 => ![0,1,2]
    | 1 => ![3,4,5]
    | 2 => ![0,3,6,7]
    | 3 => ![1,4,6,8]
    | 4 => ![2,5,7,8]
  live := fun i => decide (i≠9)

def ten : Layout where
  d := ![4,4,4,4,4]
  pos := fun i => match i with
    | 0 => ![0,1,2,9]
    | 1 => ![3,4,5,9]
    | 2 => ![0,3,6,7]
    | 3 => ![1,4,6,8]
    | 4 => ![2,5,7,8]
  live := fun _ => true

def assemble (L : Layout) (R : Rows) (b : Bool) : ℕ :=
  let g (i : Fin 5) := if b then expand (L.pos i) (R i).1 else neg (expand (L.pos i) (R i).2)
  g 0 &&& g 1 &&& g 2 &&& g 3 &&& g 4

lemma assembly (L : Layout) (R : Rows) (b : Bool) (x : X) :
    read (assemble L R b) x=true ↔
    ∀ i : Fin 5, (if b then (R i).1 else (R i).2).testBit (key (x ∘ L.pos i))=b := by
  cases b <;> simp only [assemble,Bool.false_eq_true,↓reduceIte,read_and,read_neg,expand_bit,
    Bool.and_eq_true,Bool.not_eq_true']
  all_goals
    constructor
    · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
    intro h
    exact ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

def result (L : Layout) (R : Rows) (i j : Idx) (P : Proof) : Sample :=
  ⟨assemble L R true,assemble L R false,i,j,P⟩

def works (L : Layout) (R : Rows) (i j : Idx) (P : Proof) :=
  L.live i && L.live j && (result L R i j P).ok

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
