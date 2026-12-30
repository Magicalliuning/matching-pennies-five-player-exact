import RowReplace

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
variable {d : ℕ} {r : Entry}

def ordered (d : ℕ) (r : Entry) :=
  (List.range (2^d)).all fun x =>
    if r.1.testBit x then
      (List.range (2^d)).all fun y => if (x &&& y) == x then r.2.testBit y else true
    else true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem ordered_all (hd : d=2 ∨ d=3 ∨ d=4) :
    (book d).all (ordered d)=true := by
  rcases hd with rfl|rfl|rfl <;> decide

theorem grows (hd : d=2 ∨ d=3 ∨ d=4) (hr : r∈book d)
    (x y : Seq d) (hh : r.1.testBit (key x)=true) (ht : r.2.testBit (key y)=false) :
    ∃ i, x i=true ∧ y i=false := by
  by_contra! hn
  have hs : key x &&& key y = key x := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j<d
    · let i : Fin d := ⟨j,hj⟩
      rw [show (key x).testBit j=x i from key_bit x i,
        show (key y).testBit j=y i from key_bit y i]
      cases h : x i
      · rfl
      have hy : y i=true := by
        by_contra hy
        have hh' := hn i h
        cases e : y i <;> simp [e] at hh' hy
      rw [hy]
      rfl
    rw [Nat.testBit_lt_two_pow ((key_lt x).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hj)))]
    rfl
  have h0 := List.all_eq_true.mp (ordered_all hd) r hr
  have h1 := List.all_eq_true.mp h0 (key x) (List.mem_range.mpr (key_lt x))
  rw [if_pos hh] at h1
  have h2 := List.all_eq_true.mp h1 (key y) (List.mem_range.mpr (key_lt y))
  simp [hs,ht] at h2

/-- The input positions are ordered separately at each endpoint. -/
structure Layout where
  edge : Fin 8 → Die 5
  deg : Fin 5 → ℕ
  pos : (i : Fin 5) → Fin (deg i) → Fin 8
  backup : Backup edge
  degree : ∀ i, deg i=2 ∨ deg i=3 ∨ deg i=4
  seen : ∀ i, Incidence edge i (pos i)

abbrev Rows := Fin 5 → Entry
variable (L : Layout)

def Coherent (R : Rows) :=
  (∀ i, R i∈book (L.deg i)) ∧
    ∃ c : Fin 8 → ℕ, ∀ i (j : Fin (L.deg i)),
      colour (L.deg i) (R i).1 (R i).2 j.val = c (L.pos i j)

def GoodH (R : Rows) (x : Seq 8) := ∀ i, (R i).1.testBit (key (x ∘ L.pos i))=true
def GoodT (R : Rows) (y : Seq 8) := ∀ i, (R i).2.testBit (key (y ∘ L.pos i))=false

open Classical in
noncomputable def flag (H : Seq 8 → Prop) : Kernel (Fin 8) := fun x => if H x then 1 else 0

theorem flag_range (H : Seq 8 → Prop) (x : Seq 8) : flag H x∈Set.Icc (0:ℝ) 1 := by
  unfold flag
  split <;> simp

theorem flag_pos {H : Seq 8 → Prop} {x : Seq 8} : Pos (flag H) x ↔ H x := by
  unfold Pos flag
  split <;> simp_all

theorem oriented_rows {R : Rows} (hr : Coherent L R) :
    Each L.edge (Pos (flag (GoodH L R))) (Pos (flag (GoodT L R))) := by
  intro x y hx hy i
  obtain ⟨j,h1,h2⟩ := grows (L.degree i) (hr.1 i) (x ∘ L.pos i) (y ∘ L.pos i)
    ((flag_pos.mp hx) i) ((flag_pos.mp hy) i)
  exact ⟨_,((L.seen i).2 _).mpr ⟨j,rfl⟩,h1,h2⟩

theorem recover {R : Rows} (hr : Coherent L R) (p : Bias (Fin 8))
    {n k : ℕ} (hn : n=5+2*k) (a : BinaryReduction.I) :
    ∃ f : OMA.S_matching_pennies_pairwise_shared_dice.Profile n, (∀ i, Measurable (f i)) ∧
      (a:ℝ)^k * avg p (flag (GoodH L R)) ≤ probAllHeads f ∧
      (1-(a:ℝ))^k * avg p (flag (GoodT L R)) ≤ probAllTails f := by
  let v : Fin 5 ↪ Fin n := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h =>
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine realize p (transport v (e:=L.edge) ?_) (fun x => (flag_range _ x).2)
    (fun x => (flag_range _ x).2) a (by simpa using hn)
  intro x y hx hy i _
  obtain ⟨j,hj,h1,h2⟩ := oriented_rows L hr x y hx hy i
  exact ⟨j,hj,by simp [h1,h2]⟩

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
