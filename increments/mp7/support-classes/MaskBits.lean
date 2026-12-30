import OrderedSeven

/-! Binary input masks use coordinate zero as the least significant bit.
One bit represents the truth value on each configuration of the ten
possible edges in the five-player part. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Profile (key key_bit key_step key_lt Seq)
open Ordered (setBit equal)
set_option exponentiation.threshold 1100
abbrev X := Seq 10
abbrev Idx := Fin 10
def read (m : ℕ) (x : X) : Bool := m.testBit (key x)
def topBits : ℕ := 2^1024-1
def jump (i : Idx) := 2^i.val
def zeros (i : Idx) := topBits/(2^jump i+1)
def ones (i : Idx) := zeros i <<< jump i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
lemma check_zero :
    (List.finRange 10).all (fun i => (List.range 1024).all
      (fun n => (zeros i).testBit n == !(n.testBit i.val)))=true := by decide

lemma read_zero (i : Idx) (x : X) : read (zeros i) x= !(x i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check_zero i (List.mem_finRange i))
    (key x) (List.mem_range.mpr (key_lt x))
  rw [beq_iff_eq,key_bit] at h
  exact h

lemma read_top (x : X) : read topBits x=true := by
  have hn := key_lt x
  rw [read,topBits,Nat.testBit_two_pow_sub_one]
  simp only [show key x<1024 from hn,decide_true]

lemma read_and (a b : ℕ) (x : X) : read (a &&& b) x=(read a x && read b x) :=
  Nat.testBit_and _ _ _
lemma read_or (a b : ℕ) (x : X) : read (a ||| b) x=(read a x || read b x) :=
  Nat.testBit_or _ _ _
lemma read_xor (a b : ℕ) (x : X) : read (a ^^^ b) x=(read a x ^^ read b x) :=
  Nat.testBit_xor _ _ _

def neg (a : ℕ) := a ^^^ topBits
lemma read_neg (a : ℕ) (x : X) : read (neg a) x= !(read a x) := by
  rw [neg,read_xor,read_top]
  cases read a x <;> rfl

lemma step_lo (i : Idx) {x : X} (hx : x i=false) :
    key (setBit i true x)=key x+jump i := by
  unfold setBit jump
  have h := key_step x i
  rw [←hx,Function.update_eq_self] at h
  exact h

lemma step_hi (i : Idx) {x : X} (hx : x i=true) :
    key x=key (setBit i false x)+jump i := by
  unfold setBit jump
  have h := key_step x i
  rw [←hx,Function.update_eq_self] at h
  exact h

lemma from_high (i : Idx) (m : ℕ) {x : X} (hx : x i=false) :
    read (m >>> jump i) x=read m (setBit i true x) := by
  rw [read,Nat.testBit_shiftRight,read,step_lo i hx,Nat.add_comm]

lemma from_low (i : Idx) (m : ℕ) {x : X} (hx : x i=true) :
    read (m <<< jump i) x=read m (setBit i false x) := by
  rw [read,Nat.testBit_shiftLeft,step_hi i hx]
  simp [read]

lemma read_one (i : Idx) (x : X) : read (neg (zeros i)) x=x i := by
  rw [read_neg,read_zero,Bool.not_not]

def high (i : Idx) (m : ℕ) := (m &&& neg (zeros i)) ||| ((m >>> jump i) &&& zeros i)
def low (i : Idx) (m : ℕ) := (m &&& zeros i) ||| ((m <<< jump i) &&& neg (zeros i))
def pin (i : Idx) (b : Bool) (m : ℕ) := if b then high i m else low i m

theorem read_pin (i : Idx) (b : Bool) (m : ℕ) :
    read (pin i b m) = read m ∘ setBit i b := by
  funext x
  cases b <;> cases hx : x i
  · have he : setBit i false x=x := by rw [setBit,←hx,Function.update_eq_self]
    simp [pin,low,read_or,read_and,read_one,read_zero,hx,he]
  · simp [pin,low,read_or,read_and,read_one,read_zero,hx,from_low i m hx]
  · simp [pin,high,read_or,read_and,read_one,read_zero,hx,from_high i m hx]
  have he : setBit i true x=x := by rw [setBit,←hx,Function.update_eq_self]
  simp [pin,high,read_or,read_and,read_one,read_zero,hx,he]

def same (i j : Idx) (m : ℕ) :=
  (pin j false m &&& zeros i) ||| (pin j true m &&& neg (zeros i))

theorem read_same (i j : Idx) (m : ℕ) :
    read (same i j m) = read m ∘ equal i j := by
  funext x
  cases hx : x i <;>
    simp [same,read_or,read_and,read_one,read_zero,hx,read_pin,equal,setBit]

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
