import MaskBits

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Ordered (Tree)

set_option exponentiation.threshold 1100

def touches (v : ℕ) (i : Idx) := v.testBit i.val

def lower (v : ℕ) (m : ℕ) (i : Idx) :=
  if touches v i then m else pin i true m

def forget (v m : ℕ) := (List.finRange 10).foldl (lower v) m

def fill (v : ℕ) (l : List Idx) (y : X) := fun i =>
  if touches v i=true ∨ i∉l then y i else true

lemma push (v m : ℕ) (l : List Idx) (y : X) :
    read (l.foldl (lower v) m) y=read m (fill v l y) := by
  induction l generalizing m with
  | nil =>
    have he : fill v [] y=y := by funext i;simp [fill]
    rw [he];rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih]
    by_cases h : touches v i=true
    · rw [lower,if_pos h]
      apply congrArg (read m)
      funext j
      by_cases he : j=i
      · simp [fill,he,h]
      simp [fill,he]
    rw [lower,if_neg h,read_pin,Function.comp_apply]
    apply congrArg (read m)
    funext j
    by_cases he : j=i
    · simp [fill,he,h,Ordered.setBit]
    simp [fill,he,Ordered.setBit]

def cut (H T v : ℕ) := ((forget v H) &&& T)==0

theorem cut_sound {H T v : ℕ} (h : cut H T v=true) (hf : Monotone (read H))
    (x y : X) (hx : read H x=true) (hy : read T y=true) :
    ∃ j, touches v j=true ∧ x j=true ∧ y j=false := by
  by_contra! hn
  have he : ∀ j, touches v j=true ∨ j∉List.finRange 10 → x j=true → y j=true := by
    intro j hj ha
    have hb := hn j (hj.resolve_right (by simp)) ha
    cases h1 : y j
    · exact (hb h1).elim
    rfl
  have hxy : x ≤ fill v (List.finRange 10) y := by
    intro i
    unfold fill
    split
    · next hh =>
      cases h1 : x i
      · exact Bool.false_le _
      rw [he i hh h1]
    exact Bool.le_true _
  have h0 : read (forget v H) y=true := by
    rw [forget,push]
    exact le_antisymm (Bool.le_true _) (hx.ge.trans (hf hxy))
  have hh := congrArg (fun m => read m y) (beq_iff_eq.mp (show (forget v H &&& T)==0 from h))
  rw [read_and,h0,hy] at hh
  simp [read] at hh

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
