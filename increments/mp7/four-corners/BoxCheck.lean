import BoxMove
import CellCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I)
open SharedDice.Alternating (Good corner)
open Box (Axes Fixed)
noncomputable section

theorem frozen {G : List Gate} {e : Fin 8 → Die 5} (hv : visible G e)
    {p : Bias (Fin 8)} (h : Fixed p) (k : ℕ) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k*avg p (event G true)) ((1-(a:ℝ))^k*avg p (event G false)) ≤ w := by
  obtain ⟨i,h⟩ := h
  obtain ⟨b,hb⟩ : ∃ b, Cell.pin p i b=p := by
    rcases h with h|h
    · refine ⟨false,?_⟩
      simp only [Cell.pin,Bool.false_eq_true,↓reduceIte,←h,Function.update_eq_self]
    refine ⟨true,?_⟩
    simp only [Cell.pin,↓reduceIte,←h,Function.update_eq_self]
  let X := fun z : Roll (Fin 8) => Function.update z i b
  have ha (c : Bool) : avg p (event G c) = avg p (event G c ∘ X) := by
    have H := Cell.fixed p i b (event G c)
    rw [hb] at H
    exact H
  rw [ha true,ha false]
  obtain ⟨j,hj⟩ := exists_ne i
  refine rewire_five p (e:=Cell.replace e i j) ?_ (fun _ => (good _ _ _).2)
    (fun _ => (good _ _ _).2) a (Cell.seven e hj.symm) hw
  intro x y hx hy v hv'
  obtain ⟨d,hd,hd'⟩ := separates hv (X x) (X y) hx hy v hv'
  have hne : d ≠ i := by rintro rfl; exact hd' (by simp [X])
  exact ⟨d,by simpa [Cell.replace,hne] using hd,by simpa [X,hne] using hd'⟩

def fourTest (G : List Gate) (s : Axes (Fin 8)) (b : Bool) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
    let z := vector x0 x1 x2 x3 x4 x5 x6 x7
    let R := Box.set s b z
    let V := fun i j k l => allBits G (!b) (R i j k l)
    let test := fun i j => (V i j true false).toNat+(V i j false true).toNat ≤
      (V i j true true).toNat+(V i j false false).toNat
    (allBits G b z=true → z s.i=b ∧ z s.j=b ∧ z s.k=b ∧ z s.l=b) ∧
    (∀ i j, V i j false false=V false false false false) ∧
    (∀ k l, V false false k l=V false false false false) ∧ test true false ∧ test false true

lemma corner_ok {a b c d : Bool} (h : b.toNat+c.toNat ≤ a.toNat+d.toNat) :
    (0:ℝ) ≤ (if a then 1 else 0)-(if b then 1 else 0)-(if c then 1 else 0)+
      (if d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Bool.toNat] at *

theorem drop_square {G : List Gate} (s : Axes (Fin 8)) (b : Bool)
    (hc : fourTest G s b) (p : Bias (Fin 8)) :
    ∃ q, Fixed q ∧ ∀ c : Bool, avg p (event G c) ≤ avg q (event G c) := by
  have checks (z : Roll (Fin 8)) := hc (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
  have hf (z : Roll (Fin 8)) : Box.Force
      (fun i j k l => event G b (Box.set s b z i j k l)) := by
    intro i j k l h
    let x := Box.set s b z i j k l
    change event G b x = 0
    apply if_neg
    intro hh
    have ht := checks x
    rw [vec_identity] at ht
    have H := ht.1 hh
    simp only [x,Box.set,Function.update_self,Function.update_of_ne s.ij.symm,
      Function.update_of_ne s.ik.symm,Function.update_of_ne s.jk.symm,
      Function.update_of_ne s.il.symm,Function.update_of_ne s.jl.symm,
      Function.update_of_ne s.kl.symm] at H
    rcases h with rfl|rfl|rfl|rfl <;> cases b <;> simp [Box.shade] at H
  have hg (z : Roll (Fin 8)) : Good
      (fun i j k l => event G (!b) (Box.set s b z i j k l)) := by
    have ht := checks z
    rw [vec_identity] at ht
    obtain ⟨_,h1,h2,h3,h4⟩ := ht
    refine ⟨?_,?_,corner_ok h3,corner_ok h4⟩
    · intro i j
      simp only [event,h1 i j]
    intro k l
    simp only [event,h2 k l]
  obtain ⟨q,hh,hb,hn⟩ := Box.eliminate s b p hf hg
  refine ⟨q,hh,?_⟩
  intro c
  cases b <;> cases c <;> first | exact hb.ge | exact hn

theorem by_square {G : List Gate} (e : Fin 8 → Die 5) (s : Axes (Fin 8)) (b : Bool)
    (hv : visible G e) (hc : fourTest G s b) : Bounded G := by
  intro p k a w hw
  obtain ⟨q,hq,hm⟩ := drop_square s b hc p
  exact (min_le_min (mul_le_mul_of_nonneg_left (hm true) (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left (hm false) (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (frozen hv hq k a hw)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
