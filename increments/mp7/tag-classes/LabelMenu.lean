import LabelScan

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx nine ten)

instance (L : Layout) (a : Sym) : Decidable (Valid L a) := by
  unfold Valid
  infer_instance

instance (q : Quad) : Decidable (Square q) := by
  unfold Square
  infer_instance

def isValid (L : Layout) (a : Sym) : Bool := decide (Valid L a)
def isSquare (q : Quad) : Bool := decide (Square q)

lemma from_valid {L : Layout} {a : Sym} (h : isValid L a=true) : Valid L a :=
  of_decide_eq_true h

lemma from_square {q : Quad} (h : isSquare q=true) : Square q :=
  of_decide_eq_true h

lemma getD_all {α : Type} {xs : List α} {F : α → Bool} {v : α}
    (h : xs.all F=true) (h0 : F v=true) (j : ℕ) : F (xs[j]?.getD v)=true := by
  cases he : xs[j]? with
  | none => exact h0
  | some u => exact List.all_eq_true.mp h u (List.mem_of_getElem? he)

lemma identityCheck (L : Layout) : isValid L identity=true := decide_eq_true (identity_valid L)

def square0 : Quad := ⟨0,4,1,3⟩
lemma square0_valid : isSquare square0=true := by decide

def prepare {L : Layout} (syms : List Sym) (qs : List Quad)
    (hs : syms.all (isValid L)=true) (hq : qs.all isSquare=true) : Menu L where
  sym k := syms[k]?.getD identity
  good k := from_valid (getD_all hs (identityCheck L) k)
  square k := qs[k]?.getD square0
  loop k := from_square (getD_all hq square0_valid k)

def candidates (L : Layout) (k : ℕ) : List Bundles.Profile.Rows :=
  let z := decode k
  (localOptions L z 0).flatMap fun a =>
  (localOptions L z 1).flatMap fun b =>
  (localOptions L z 2).flatMap fun c =>
  (localOptions L z 3).flatMap fun d =>
  (localOptions L z 4).map fun e => ![a,b,c,d,e]

lemma complete {L : Layout} {k : ℕ} {R : Bundles.Profile.Rows}
    (h : Config L (decode k) R) : R∈candidates L k := by
  refine List.mem_flatMap.mpr ⟨_,h 0,List.mem_flatMap.mpr ⟨_,h 1,
    List.mem_flatMap.mpr ⟨_,h 2,List.mem_flatMap.mpr ⟨_,h 3,
    List.mem_map.mpr ⟨_,h 4,?_⟩⟩⟩⟩⟩
  funext j
  fin_cases j <;> rfl

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
