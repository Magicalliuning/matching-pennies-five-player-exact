import MaskBuckets

/-! A finite read-only index of rows already covered or explicitly
retained. Each stored integer is checked against its entire source list. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
open Profile (Rows Entry)
noncomputable section
set_option exponentiation.threshold 1100

def atEntry (z : ℕ) : Entry := (z%65536,(z >>> 16)%65536)

def atTuple (z : ℕ) : Tuple :=
  ⟨atEntry z,atEntry (z >>> 32),atEntry (z >>> 64),atEntry (z >>> 96),atEntry (z >>> 128)⟩

def tupleMatch (r s : Tuple) :=
  (r.a==s.a) && (r.b==s.b) && (r.c==s.c) && (r.d==s.d) && (r.e==s.e)

lemma same_tuple {r s : Tuple} (h : tupleMatch r s=true) : r=s := by
  cases r; cases s
  simp only [tupleMatch,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def verifyWords : List Tuple → ℕ → Bool
  | [], _ => true
  | a::l, z => tupleMatch a (atTuple z) && verifyWords l (z >>> 160)

theorem stored {l : List Tuple} {z : ℕ} (h : verifyWords l z=true) (i : ℕ)
    (hi : i<l.length) : atTuple (z >>> (160*i))∈l := by
  induction l generalizing z i with
  | nil => simp at hi
  | cons a l ih =>
    rw [verifyWords,Bool.and_eq_true] at h
    cases i with
    | zero => simp [←same_tuple h.1]
    | succ i =>
      have hn : i<l.length := Nat.lt_of_succ_lt_succ hi
      have hh := ih h.2 i hn
      rw [←Nat.shiftRight_add,show 160+160*i=160*(i+1) by omega] at hh
      exact List.mem_cons_of_mem _ hh

def Offered (L : Layout) (E : List Tuple) (r : Tuple) := Can L r.rows ∨ r∈E

structure Store (L : Layout) (E : List Tuple) where
  get : ℕ → Tuple
  ok : ∀ j,Offered L E (get j)

variable {L : Layout} {E : List Tuple}

def pack {xs : List Tuple} (h : ∀ r∈xs, Offered L E r) {z len : ℕ}
    (hz : verifyWords xs z=true) (hl : xs.length=len) (hp : len>0) : Store L E where
  get j := atTuple (z >>> (160*(j%len)))
  ok j := h _ (stored hz _ (by rw [hl]; exact Nat.mod_lt j hp))

def packGood {xs : List Tuple} (g : Good L xs) {z len : ℕ}
    (hz : verifyWords xs z=true) (hl : xs.length=len) (hp : len>0) : Store L E :=
  pack (fun r h => Or.inl (g r h)) hz hl hp

def packExtra {z len : ℕ} (hz : verifyWords E z=true) (hl : E.length=len) (hp : len>0) :
    Store L E := pack (fun _ h => Or.inr h) hz hl hp

def combine (m : ℕ) (a b : Store L E) : Store L E where
  get i := if i<m then a.get i else b.get (i-m)
  ok i := by
    split
    · exact a.ok _
    exact b.ok _

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
