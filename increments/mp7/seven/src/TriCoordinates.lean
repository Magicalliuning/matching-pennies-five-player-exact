import TriPenalty

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def dye (b x : Bool) : Bool := if b then x else !x
lemma dye_invol (b x : Bool) : dye b (dye b x) = x := by cases b <;> cases x <;> rfl

lemma bern_pull (p : Bias) (d : Axis) (b : Bool) (f : Bool → Kernel)
    (h : ∀ c, Ignores (f c) d) :
    avg p (fun z => f (dye b (z d)) z) =
      bern (prob (p d) b) (fun x => avg p (f x)) := by
  have he (v : Bool) : avg (pin p d v) (fun z => f (dye b (z d)) z) =
      avg p (f (dye b v)) := by
    rw [← pin_relabel p d v _ (h (dye b v))]
    unfold avg
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases (mass_good (pin p d v) z).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul]
    · dsimp only
      rw [support_pin_eq hz]
  rw [avg_split p d,he,he]
  cases b <;> simp [bern,dye,prob,add_comm]

lemma law3_apply (p : Bias) {d e f : Axis} (hde : d ≠ e) (hef : e ≠ f) (hfd : f ≠ d)
    (b : Bool) (g : Bool → Bool → Bool → ℝ) :
    avg p (fun z => g (dye b (z d)) (dye b (z e)) (dye b (z f))) =
      law3 (prob (p d) b) (prob (p e) b) (prob (p f) b) g := by
  rw [bern_pull p d b (fun a z => g a (dye b (z e)) (dye b (z f)))
    (by intro a x y h;dsimp only;rw [h e hde.symm,h f hfd])]
  unfold law3
  congr 1
  funext a
  rw [bern_pull p e b (fun c z => g a c (dye b (z f)))
    (by intro c x y h; dsimp only; rw [h f hef.symm])]
  congr 1
  funext c
  rw [bern_pull p f b (fun j _ => g a c j) (by intro j x y _;rfl)]
  simp only [avg_const]

structure Triangle where
  i : Player
  j : Player
  k : Player
  ij : i ≠ j
  jk : j ≠ k
  ki : k ≠ i

namespace Triangle
def team (r : Triangle) : Team := {r.i,r.j,r.k}
def d (r : Triangle) := spoke r.k r.i
def e (r : Triangle) := spoke r.i r.j
def f (r : Triangle) := spoke r.j r.k

lemma edges (r : Triangle) :
    r.d.val = {r.k,r.i} ∧ r.e.val = {r.i,r.j} ∧ r.f.val = {r.j,r.k} := by
  simp [d,e,f,spoke,r.ij,r.jk,r.ki]

lemma distinct (r : Triangle) : r.d ≠ r.e ∧ r.e ≠ r.f ∧ r.f ≠ r.d := by
  obtain ⟨hd,he,hf⟩ := r.edges
  have hd' : r.k ∈ r.d.val := by rw [hd];simp
  have he' : r.i ∈ r.e.val := by rw [he];simp
  have hf' : r.j ∈ r.f.val := by rw [hf];simp
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [h,he] at hd'
    simp [r.ki,r.jk.symm] at hd'
  · rw [h,hf] at he'
    simp [r.ij,r.ki.symm] at he'
  · rw [h,hd] at hf'
    simp [r.jk,r.ij.symm] at hf'

def Two (r : Triangle) (i : Player) (d e : Axis) :=
  ∀ l ∈ internal r.team, i ∈ l.val → l = d ∨ l = e

lemma as_two (r : Triangle) :
    r.Two r.i r.d r.e ∧ r.Two r.j r.e r.f ∧ r.Two r.k r.f r.d := by
  have hd (i j : Player) (h : i ≠ j) {l : Axis} (hi : i ∈ l.val) (hj : j ∈ l.val) :
      l = spoke i j := spoke_only h hi hj
  have pick (i : Player) (l : Axis) (hl : l ∈ internal r.team) (hi : i ∈ l.val) :
      ∃ j ∈ r.team, i ≠ j ∧ j ∈ l.val := by
    have hx : 1 < l.val.card := by rw [l.property];decide
    obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne hx i
    exact ⟨j,(Finset.mem_filter.mp hl).2 hj,hji.symm,hj⟩
  refine ⟨?_,?_,?_⟩
  · intro l hl hi
    obtain ⟨j,hj,hne,hv⟩ := pick r.i l hl hi
    simp only [team,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with he|he|he
    · exact False.elim (hne he.symm)
    · subst j;exact .inr (hd _ _ r.ij hi hv)
    · subst j;exact .inl (hd _ _ r.ki hv hi)
  · intro l hl hi
    obtain ⟨j,hj,hne,hv⟩ := pick r.j l hl hi
    simp only [team,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with he|he|he
    · subst j;exact .inl (hd _ _ r.ij hv hi)
    · exact False.elim (hne he.symm)
    · subst j;exact .inr (hd _ _ r.jk hi hv)
  · intro l hl hi
    obtain ⟨j,hj,hne,hv⟩ := pick r.k l hl hi
    simp only [team,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with he|he|he
    · subst j;exact .inr (hd _ _ r.ki hi hv)
    · subst j;exact .inl (hd _ _ r.jk hv hi)
    · exact False.elim (hne he.symm)

def row (r : Triangle) (t : Tab) (b : Bool) (i : Player) (d e : Axis) (z : Roll) : Rule :=
  fun x y => decide (output t i (patch (internal r.team) z
    (fun j => if j=d then dye b x else if j=e then dye b y else false)) =
      if b then 1 else 0)

lemma row_uses (r : Triangle) (t : Tab) (b : Bool) (i : Player) (d e : Axis) :
    Uses (extAt r.team i) (fun z => loss (r.row t b i d e z)) := by
  intro x y hy
  dsimp only
  congr 1
  funext a c
  unfold row
  rw [output_ext hy]

lemma row_read (r : Triangle) {t : Tab} (ht : Admissible t) (b s : Bool)
    {i : Player} {d e : Axis} (hde : d ≠ e) (hr : r.Two i d e) (z y : Roll) :
    face (dye b s) (output t i (patch (internal r.team) z y)) =
      colour s (r.row t b i d e z (dye b (y d)) (dye b (y e))) := by
  have hx : output t i (patch (internal r.team) z y) =
      output t i (patch (internal r.team) z
        (fun j => if j=d then dye b (dye b (y d)) else
          if j=e then dye b (dye b (y e)) else false)) := by
    unfold output
    congr 1
    funext j
    by_cases hj : j.val ∈ internal r.team
    · simp only [patch,if_pos hj]
      rcases hr j.val hj j.property with h|h
      · rw [h]; simp [dye_invol]
      · rw [h]; simp [dye_invol,hde.symm]
    · simp [patch,hj]
  have hu : output t i (patch (internal r.team) z y) = 0 ∨
      output t i (patch (internal r.team) z y) = 1 := ht.2 i _
  unfold row
  rw [← hx]
  cases b <;> cases s <;> rcases hu with h | h <;> simp [h,colour,face,dye,flag]

def rowI (r : Triangle) (t : Tab) (b : Bool) (z : Roll) := r.row t b r.i r.d r.e z
def rowJ (r : Triangle) (t : Tab) (b : Bool) (z : Roll) := r.row t b r.j r.e r.f z
def rowK (r : Triangle) (t : Tab) (b : Bool) (z : Roll) := r.row t b r.k r.f r.d z

theorem evaluate (r : Triangle) {t : Tab} (ht : Admissible t) (p : Bias)
    (b s : Bool) (z : Roll) :
    block t p (dye b s) r.team z =
    mass3 (prob (p r.d) b) (prob (p r.e) b) (prob (p r.f) b)
      (r.rowI t b z) (r.rowJ t b z) (r.rowK t b z) s := by
  unfold mass3
  obtain ⟨hde,hef,hfd⟩ := r.distinct
  rw [← law3_apply p hde hef hfd]
  unfold block
  congr 1
  funext y
  unfold raw
  rw [team,Finset.prod_insert (by simp [r.ij,r.ki.symm] : r.i ∉ ({r.j,r.k} : Team)),
    Finset.prod_insert (by simp [r.jk] : r.j ∉ ({r.k} : Team)), Finset.prod_singleton]
  rw [show ({r.i,r.j,r.k} : Team) = r.team from rfl]
  obtain ⟨hi,hj,hk⟩ := r.as_two
  rw [r.row_read ht b s hde hi,r.row_read ht b s hef hj,r.row_read ht b s hfd hk,←mul_assoc]
  rfl
end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
