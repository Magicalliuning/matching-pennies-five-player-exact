import MaskResult

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Profile (Rows Entry)
set_option exponentiation.threshold 1100
structure Tuple where
  a : Entry
  b : Entry
  c : Entry
  d : Entry
  e : Entry

def Tuple.rows (r : Tuple) : Rows := ![r.a,r.b,r.c,r.d,r.e]

def tuple (R : Rows) : Tuple := ⟨R 0,R 1,R 2,R 3,R 4⟩

theorem row_eq (R : Rows) : (tuple R).rows=R := by
  funext i;fin_cases i <;> rfl

structure Test where
  r : Tuple
  i : Idx
  j : Idx
  P : Proof

def verified (L : Layout) (A : List Test) :=
  A.all fun t => works L t.r.rows t.i t.j t.P

def Escape (L : Layout) (r : Tuple) :=
  ∃ i j P, works L r.rows i j P=true

def SafeList (L : Layout) (A : List Tuple) :=
  ∀ r∈A, Escape L r

theorem accept {L : Layout} {A : List Test} (h : verified L A=true) :
    SafeList L (A.map Test.r) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact ⟨t.i,t.j,t.P,List.all_eq_true.mp h t ht⟩

theorem concat {L : Layout} {a b : List Tuple} (ha : SafeList L a) (hb : SafeList L b) :
    SafeList L (a++b) := by
  intro t h
  exact (List.mem_append.mp h).elim (ha t) (hb t)

theorem excluded {L : Layout} {A : List Tuple} (h : SafeList L A) {R : Rows}
    (hr : Seven.DenseFive.Survives L R) : tuple R ∉ A := by
  intro hR
  obtain ⟨i,j,P,hp⟩ := h _ hR
  rw [row_eq,hr.2 i j P] at hp
  contradiction

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
