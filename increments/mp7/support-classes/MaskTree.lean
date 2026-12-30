import MaskOrder

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Ordered (Tree)
set_option exponentiation.threshold 1100

inductive Proof where
  | wire (a b c d e : ℕ)
  | merge (i j : Idx) (same lowI highI lowJ highJ : Proof)
  | order (i j : Idx) (a b c d : Bool) (lower upper : Proof)

def verify : Proof → ℕ → ℕ → Bool
  | .wire a b c d e,H,T => valid ![a,b,c,d,e] H T
  | .merge i j s l r u v,H,T =>
    i != j && verify s (same i j H) (same i j T) &&
      verify l (pin i false H) (pin i false T) && verify r (pin i true H) (pin i true T) &&
      verify u (pin j false H) (pin j false T) && verify v (pin j true H) (pin j true T)
  | .order i j a b c d l r,H,T =>
    verify l (option i j a H) (option i j b T) &&
    verify r (option j i c H) (option j i d T)

lemma ind_mono : Monotone ind := by
  intro a b h
  cases a <;> cases b <;> first | exact le_rfl | exact zero_le_one | exact ((by decide : ¬true≤false) h).elim

theorem sound {H T : ℕ} {P : Proof} (hc : verify P H T=true) (hf : Monotone (read H)) :
    Tree 5 Finset.univ (ind ∘ read H) (ind ∘ read T) := by
  induction P generalizing H T with
  | wire a b c d e =>
    rw [verify] at hc
    exact wired hc hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hne,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := hc
    refine Tree.step i j hne (ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs h1 (by rw [read_same];exact hf.comp (Ordered.same_mono _ _))
      rw [read_same,read_same] at hh
      exact hh
    · intro b
      cases b
      · have hh := hl h2 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
        rw [read_pin,read_pin] at hh
        exact hh
      have hh := hr h3 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
      rw [read_pin,read_pin] at hh
      exact hh
    intro b
    cases b
    · have hh := hu h4 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
      rw [read_pin,read_pin] at hh
      exact hh
    have hh := hv h5 (by rw [read_pin];exact hf.comp (Ordered.pin_mono _ _))
    rw [read_pin,read_pin] at hh
    exact hh
  | order i j a b c d l r hl hr =>
    rw [verify,Bool.and_eq_true] at hc
    exact Tree.order i j (option_moves i j a _) (option_moves i j b _) (option_moves j i c _)
      (option_moves j i d _) (hl hc.1 (option_mono i j a hf)) (hr hc.2 (option_mono j i c hf))

def upward (H : ℕ) :=
  (List.finRange 10).all fun i => (pin i false H &&& pin i true H)==pin i false H

lemma mono_of_upward {H : ℕ} (hh : upward H=true) : Monotone (read H) := by
  have h (z : X) (i : Idx) :
      read H (Ordered.setBit i false z)≤read H (Ordered.setBit i true z) := by
    have he := congrArg (fun m => read m z)
      (beq_iff_eq.mp (List.all_eq_true.mp hh i (List.mem_finRange _)))
    simp only [read_and,read_pin,Function.comp_apply] at he
    cases h1 : read H (Ordered.setBit i false z) <;>
      cases h2 : read H (Ordered.setBit i true z) <;> simp [h1,h2] at he ⊢
  intro x y hxy
  have hu (S : Finset Idx) : read H x≤read H (patch S x y) := by
    induction S using Finset.induction_on with
    | empty => rw [show patch ∅ x y=x by funext j;simp [patch]]
    | @insert i S hi ih =>
      apply ih.trans
      have h0 : patch (insert i S) x y=Ordered.setBit i (y i) (patch S x y) := by
        funext j
        by_cases he : j=i
        · simp [Ordered.setBit,patch,he]
        simp [Ordered.setBit,patch,he]
      rw [h0]
      by_cases he : x i=y i
      · have hv : y i=patch S x y i := by simp [patch,hi,he]
        rw [hv,Ordered.setBit,Function.update_eq_self]
      have hi' : x i=false ∧ y i=true := by
        have hv := hxy i
        cases e1 : x i <;> cases e2 : y i <;> simp [e1,e2] at he hv ⊢
        exact ((by decide : ¬true≤false) hv).elim
      rw [hi'.2]
      have ha : Ordered.setBit i false (patch S x y) = patch S x y := by
        have hh : patch S x y i=false := by simp [patch,hi,hi'.1]
        rw [Ordered.setBit,←hh,Function.update_eq_self]
      have hl := h (patch S x y) i
      rwa [ha] at hl
  have hv := hu Finset.univ
  rwa [show patch Finset.univ x y=y by funext j;simp [patch]] at hv

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
