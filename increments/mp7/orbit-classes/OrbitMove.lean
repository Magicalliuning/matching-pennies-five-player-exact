import LabelMenu

/-! Reindex local projections before looking up a stored certificate.
Only one implication per colour is required. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx X Can state Present assembly)
open Bundles.Profile (Rows Entry Seq key key_lt key_bit turn twist)
noncomputable section
variable {L : Layout} {a : Sym}

def fromBit {d : ℕ} (v : Fin d → Idx) (m : ℕ) (j : Idx) :=
  (List.finRange d).any fun i => v i == j && m.testBit i.val

lemma getBit {d : ℕ} {v : Fin d → Idx} {j : Idx} (h : ∃ i,v i=j) (x : X) :
    fromBit v (key (x ∘ v)) j=x j := by
  apply Bool.eq_iff_iff.mpr
  unfold fromBit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,_,hi⟩
    simp only [Bool.and_eq_true,beq_iff_eq,key_bit,Function.comp_apply] at hi
    rw [←hi.1]
    exact hi.2
  intro hx
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,List.mem_finRange _,by simp [key_bit,hx]⟩

def hword (L : Layout) (a : Sym) (b : Bool) (i : Fin 5) (m : ℕ) :=
  key fun j => turn b (fromBit (L.pos (a.perm i)) m (a.reindex (L.pos i j)))

def asPerm (a : Sym) (ha : Valid L a) : Equiv.Perm Idx :=
  Equiv.ofBijective a.reindex (Finite.injective_iff_bijective.mp (fun _ _ => ha.2.1 _ _))

lemma hword_at (hl : localSpec L) (ha : Valid L a) (b : Bool) (i : Fin 5) (x : X) :
    hword L a b i (key (x ∘ L.pos (a.perm i))) =
      key (twist (asPerm a ha) b x ∘ L.pos i) := by
  unfold hword
  apply congrArg key
  funext j
  apply congrArg (turn b)
  apply getBit
  have hj := hl.2.2.1 i j
  exact hl.2.2.2 _ _ ((ha.2.2.1 _).symm.trans hj.1)
    ((relabel_incidence ha _ _).mpr hj.2)

def localTest (L : Layout) (a : Sym) (b : Bool) (i : Fin 5) (u v : Entry) :=
  (List.range (2^L.d (a.perm i))).all fun m =>
    let w := hword L a b i m
    (!u.1.testBit m || (if b then !(v.2.testBit w) else v.1.testBit w)) &&
    (u.2.testBit m || (if b then v.1.testBit w else !(v.2.testBit w)))

theorem local_sound {b : Bool} {i : Fin 5} {u v : Entry} (hl : localSpec L)
    (ha : Valid L a) (h : localTest L a b i u v=true) (z : X) (s : Bool)
    (hs : (if s then u.1 else u.2).testBit (key (z ∘ L.pos (a.perm i)))=s) :
    (if turn b s then v.1 else v.2).testBit
      (key (twist (asPerm a ha) b z ∘ L.pos i))=turn b s := by
  have h0 := List.all_eq_true.mp h _ (List.mem_range.mpr (key_lt (z ∘ L.pos (a.perm i))))
  rw [hword_at hl ha] at h0
  cases b <;> cases s <;> simp [turn] at hs ⊢ <;> simp [hs] at h0 <;> tauto

theorem rows_move (hp : Present L) (hl : localSpec L) (ha : Valid L a)
    {b : Bool} {R T : Rows} (hc : ∀ i, localTest L a b i (R (a.perm i)) (T i)=true)
    (ht : Can L T) : Can L R := by
  apply Bundles.Masks.reuse (s:=hp) (h:=hp) (σ:=asPerm a ha) (c:=b) _ ht
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha.2.2.1 i).symm.trans (Finset.mem_filter.mp hi).2⟩
  intro s z hz
  apply (assembly L T _ _).mpr
  intro i
  exact local_sound hl ha (hc i) z s ((assembly L R s z).mp hz (a.perm i))

structure Adapter (L : Layout) (k : ℕ) where
  a : Sym
  ha : Valid L a
  b : Bool
  next : Fin 5 → Entry → Entry
  ok : ∀ i, ∀ r∈localOptions L (decode k) (a.perm i), localTest L a b i r (next i r)=true

def Adapter.go {k : ℕ} (f : Adapter L k) (R : Rows) : Rows :=
  fun i => f.next i (R (f.a.perm i))

lemma Adapter.sound {k : ℕ} (f : Adapter L k)
    (hp : Present L) (hl : localSpec L) {R : Rows} (h : Config L (decode k) R)
    (ht : Can L (f.go R)) : Can L R :=
  rows_move hp hl f.ha (b:=f.b) (fun i => f.ok i _ (h _)) ht

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
