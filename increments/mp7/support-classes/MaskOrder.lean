import MaskWire

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Ordered (Tree setBit equal)
set_option exponentiation.threshold 1100

def move (i j : Idx) (H : ℕ) :=
  let lo := zeros i &&& neg (zeros j)
  let hi := neg (zeros i) &&& zeros j
  let gain := pin i false (pin j true H)
  let keep := pin i true (pin j false H)
  (H &&& (neg lo ||| keep)) ||| (hi &&& gain)

lemma read_move (i j : Idx) (H : ℕ) (x : X) :
    read (move i j H) x =
    if x i=x j then read H x else
    if x i then read H x || read H (swap i j x) else read H x && read H (swap i j x) := by
  have he (h : x i≠x j) : setBit j (x i) (setBit i (x j) x)=swap i j x := by
    have h0 : i≠j := by rintro rfl;contradiction
    funext k
    by_cases hi : k=i
    · simp [swap,setBit,hi,h0]
    by_cases hj : k=j
    · simp [swap,setBit,hj]
    simp [swap,setBit,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [move,read_and,read_or,read_neg,read_zero,read_pin,Function.comp_apply]
  split
  · next h => rw [h]; cases x j <;> simp
  next h =>
    rw [←he h]
    cases hi : x i <;> cases hj : x j <;> simp [hi,hj] at h ⊢

lemma moved (i j : Idx) (H : ℕ) : Moves i j (read H) (read (move i j H)) := by
  intro x hx
  rw [read_move,hx]
  by_cases h : x i=x j
  · exact .inl (by rw [if_pos h])
  by_cases hi : x i=true
  · exact .inl (by simp [hi])
  have hu : x i=false := Bool.eq_false_iff.mpr hi
  have hv : x j=true := by cases hj : x j <;> simp [hu,hj] at h ⊢
  cases hb : read H (swap i j x)
  · refine .inr ⟨hu,hv,rfl,?_⟩
    rw [read_move,swap_twice,hx]
    simp [swap,hu,hv]
  exact .inl (by simp [hu,hv])

lemma swap_mono (i j : Idx) : Monotone (swap i j) :=
  fun _ _ h k => h (Equiv.swap i j k)

lemma move_mono {H : ℕ} (i j : Idx) (hf : Monotone (read H)) :
    Monotone (read (move i j H)) := by
  intro x y h
  have hor := hf h
  have hsw := hf (swap_mono i j h)
  have yeq : y i=y j → swap i j y=y := by
    intro he
    funext k
    by_cases hi : k=i
    · simp [swap,hi,he]
    by_cases hj : k=j
    · simp [swap,hj,he]
    simp [swap,Equiv.swap_apply_of_ne_of_ne hi hj]
  have xeq : x i=x j → swap i j x=x := by
    intro he
    funext k
    by_cases hi : k=i
    · simp [swap,hi,he]
    by_cases hj : k=j
    · simp [swap,hj,he]
    simp [swap,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [read_move,read_move]
  have hc : ∀ a b c d e f g t : Bool,
      a≤c → b≤d → e≤g → f≤t → (a=b → f=e) → (c=d → t=g) →
      (if a=b then e else if a then e || f else e && f) ≤
      (if c=d then g else if c then g || t else g && t) := by decide
  exact hc _ _ _ _ _ _ _ _ (h i) (h j) hor hsw (fun h0 => congrArg _ (xeq h0))
    (fun h0 => congrArg _ (yeq h0))

def option (i j : Idx) (b : Bool) (h : ℕ) := if b then move i j h else h

lemma option_moves (i j : Idx) (b : Bool) (h : ℕ) :
    Moves i j (read h) (read (option i j b h)) := by
  cases b
  · exact fun _ h0 => .inl h0
  exact moved _ _ _

lemma option_mono {H : ℕ} (i j : Idx) (b : Bool) (hf : Monotone (read H)) :
    Monotone (read (option i j b H)) := by
  cases b
  · exact hf
  exact move_mono _ _ hf

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
