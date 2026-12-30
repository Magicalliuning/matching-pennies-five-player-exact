import CellCases
import ShiftCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I)
open Cell (Word reduce Safe)
abbrev Transform := Roll (Fin 8) → Roll (Fin 8)

def visible (G : List Gate) (e : Fin 8 → Die 5) :=
  ∀ i : Fin 5, ∃ g∈G, ∀ j∈g.inputs, i∈(e j).val

lemma separates {G : List Gate} {e : Fin 8 → Die 5} (h : visible G e) :
    Resolves e Finset.univ (event G true) (event G false) := by
  intro x y hx hy i _
  obtain ⟨g,hg,he⟩ := h i
  have h1 : allBits G true x=true := by
    by_contra hh
    simp [event,hh] at hx
  have h2 : allBits G false y=true := by
    by_contra hh
    simp [event,hh] at hy
  have h3 := beq_iff_eq.mp (List.all_eq_true.mp h1 g hg)
  have h4 := beq_iff_eq.mp (List.all_eq_true.mp h2 g hg)
  by_contra! hn
  have hu := uses g x y (fun j hj => hn j (he j (List.mem_toFinset.mp hj)))
  simp [Gate.val,h3,h4] at hu

def Valid (G : List Gate) (X : Transform) :=
  Safe (event G true ∘ X) (event G false ∘ X)

def monotest (G : List Gate) (X : Transform) (i j : Fin 8) (r : Route)
    (z : Roll (Fin 8)) :=
  ∀ b : Bool, allBits G b (X z) = true →
    allBits r.rows b z=true ∨ z i=false ∧ z j=true ∧
      allBits G b (X (swap i j z))=false ∧ allBits r.rows b (swap i j z)=true

def permitted (G : List Gate) (X : Transform) (i j : Fin 8) (r : Route) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
    monotest G X i j r (vector x0 x1 x2 x3 x4 x5 x6 x7)

def simple (G : List Gate) (X : Transform) (r : Route) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
    let z := vector x0 x1 x2 x3 x4 x5 x6 x7
    ∀ b : Bool, allBits G b (X z)=true → allBits r.rows b z=true

variable {G : List Gate} {X : Transform} {i j : Fin 8} {r : Route}

lemma vec_identity (x : Roll (Fin 8)) :
    vector (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)=x := by
  funext i;fin_cases i <;> rfl

theorem conditional (hl : legal r) (hc : permitted G X i j r)
    (p : Bias (Fin 8)) (hp : (p j:ℝ)≤p i) :
    ∀ (k : ℕ) (a : I) (w : ℝ), IsGreatest (groupPairsValues (k+1)) w →
      min ((a:ℝ)^k*avg p (event G true ∘ X))
        ((1-(a:ℝ))^k*avg p (event G false ∘ X)) ≤ w := by
  have h (b : Bool) : Moves i j (allBits G b ∘ X) (allBits r.rows b) := by
    intro z
    have h0 := hc (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7)
    rw [vec_identity] at h0
    exact h0 b
  have hm (b : Bool) : avg p (event G b ∘ X)≤avg p (event r.rows b) := moves_le hp (h b)
  intro k a w hw
  exact (min_le_min (mul_le_mul_of_nonneg_left (hm true) (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left (hm false) (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (stable r hl p k a w hw)

theorem straightforward (r : Route) (hl : legal r) (hc : simple G X r) :
    Valid G X := by
  intro p
  apply conditional (i:=0) (j:=0) hl _ p le_rfl
  intro a b c d h f g x t ht
  exact .inl (hc a b c d h f g x t ht)

theorem ordered (i j : Fin 8) (r s : Route) (hl : legal r) (hr : permitted G X i j r)
    (hl' : legal s) (hs : permitted G X j i s) : Valid G X := by
  intro p
  rcases le_total (p j:ℝ) (p i) with h|h
  · exact conditional hl hr p h
  exact conditional hl' hs p h

theorem two_cells (e : Fin 8 → Die 5) (i j : Fin 8) (h : i≠j) (he : visible G e)
    (h30 : Valid G (reduce i j 3 0)) (h21 : Valid G (reduce i j 2 1)) : Bounded G :=
  Cell.two_cases h (separates he) (fun _ => (good _ _ _).2) (fun _ => (good _ _ _).2) h30 h21

theorem subcases (i j : Fin 8) (h : i≠j)
    (h32 : Valid G (X ∘ reduce i j 3 2)) (h31 : Valid G (X ∘ reduce i j 3 1))
    (h30 : Valid G (X ∘ reduce i j 3 0)) (h21 : Valid G (X ∘ reduce i j 2 1))
    (h20 : Valid G (X ∘ reduce i j 2 0)) (h10 : Valid G (X ∘ reduce i j 1 0)) :
    Valid G X := by
  apply Cell.split h
  exact Cell.six (P:=fun x y => Valid G (X ∘ reduce i j x y)) h32 h31 h30 h21 h20 h10
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
