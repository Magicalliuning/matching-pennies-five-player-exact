import MaskLeaf

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Ordered (Tree)
set_option exponentiation.threshold 1100
abbrev View := Fin 5 → ℕ

def proper (v : View) :=
  ((v 0 &&& v 1 &&& (v 2 ||| v 3 ||| v 4)) |||
   ((v 0 ||| v 1) &&& ((v 2 &&& v 3) ||| (v 2 &&& v 4) ||| (v 3 &&& v 4))) |||
   (v 2 &&& v 3 &&& v 4)) == 0

def valid (v : View) (H T : ℕ) :=
  proper v && cut H T (v 0) && cut H T (v 1) && cut H T (v 2) &&
    cut H T (v 3) && cut H T (v 4)

lemma size (f : Fin 5 → Bool)
    (h : ((f 0 && f 1 && (f 2 || f 3 || f 4)) ||
      ((f 0 || f 1) && ((f 2 && f 3) || (f 2 && f 4) || (f 3 && f 4))) ||
      (f 2 && f 3 && f 4))=false) :
    (Finset.univ.filter fun i => f i=true).card≤2 := by
  have e : f= ![f 0,f 1,f 2,f 3,f 4] := by funext i;fin_cases i <;> rfl
  have hc : ∀ a b c d e : Bool,
      ((a && b && (c || d || e)) ||
      ((a || b) && ((c && d) || (c && e) || (d && e))) ||
      (c && d && e))=false →
      (Finset.univ.filter fun i => ![a,b,c,d,e] i=true).card≤2 := by decide
  have q := hc _ _ _ _ _ h
  rw [←e] at q
  exact q

lemma legal {v : View} (h : proper v=true) :
    ∃ u : Idx → Die 5, ∀ j i, touches (v i) j=true → i∈(u j).val := by
  have H (j : Idx) : ∃ d : Die 5, ∀ i, touches (v i) j=true → i∈d.val := by
    let V := Finset.univ.filter (fun i => touches (v i) j=true)
    have he := congrArg (fun z : ℕ => z.testBit j.val) (beq_iff_eq.mp h)
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.zero_testBit] at he
    have hV : V.card≤2 := size (fun i => touches (v i) j) he
    obtain ⟨T,hT,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ V)
      hV (by simp)
    exact ⟨⟨T,hc⟩,fun i hi => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  exact Classical.axiomOfChoice H

theorem wired {H T : ℕ} {v : View} (h : valid v H T=true) (hf : Monotone (read H)) :
    Tree 5 Finset.univ (ind ∘ read H) (ind ∘ read T) := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  obtain ⟨u,hu⟩ := legal h0
  have hc (i : Fin 5) : cut H T (v i)=true := by
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  refine Tree.leaf u ?_ ?_ ?_
  · intro x y hx hy i _
    have hX : read H x=true := by by_contra hn; simp [ind,hn] at hx
    have hY : read T y=true := by by_contra hn; simp [ind,hn] at hy
    obtain ⟨j,hj,hx,hy⟩ := cut_sound (hc i) hf x y hX hY
    exact ⟨j,hu _ _ hj,by simp [hx,hy]⟩
  · intro x
    cases hx : read H x <;> simp [ind,hx]
  intro x
  cases hx : read T x <;> simp [ind,hx]

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
