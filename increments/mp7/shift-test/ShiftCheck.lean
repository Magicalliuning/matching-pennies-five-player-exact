import ShiftLaw

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
open BinaryReduction (I)
def Route.rows (r : Route) := List.ofFn r.gate

def Rule (G : List Gate) (i j : Fin 8) (r : Route) (z : Roll (Fin 8)) :=
  ∀ b : Bool, allBits G b z=true →
    allBits r.rows b z=true ∨
    z i=false ∧ z j=true ∧ allBits G b (swap i j z)=false ∧
      allBits r.rows b (swap i j z)=true

def accepts (G : List Gate) (i j : Fin 8) (r : Route) :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool, Rule G i j r (vector x0 x1 x2 x3 x4 x5 x6 x7)

lemma stable (r : Route) (h : legal r) : Bounded r.rows := by
  apply routed h
  intro _ _ _ _ _ _ _ _ b hb i
  exact beq_iff_eq.mp (List.all_eq_true.mp hb (r.gate i) (List.mem_ofFn.mpr ⟨i,rfl⟩))

lemma accepts_moves {G : List Gate} {i j : Fin 8} {r : Route} (h : accepts G i j r) (b : Bool) :
    Moves i j (allBits G b) (allBits r.rows b) := by
  intro x
  have hv : vector (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)=x := by
    funext a; fin_cases a <;> rfl
  have hu := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  rw [hv] at hu
  exact hu b

def AtBias (G : List Gate) (p : Bias (Fin 8)) : Prop :=
  ∀ (k : ℕ) (a : I) (w : ℝ), IsGreatest (groupPairsValues (k+1)) w →
    min ((a:ℝ)^k*avg p (event G true)) ((1-(a:ℝ))^k*avg p (event G false)) ≤ w

lemma via_order {G : List Gate} {i j : Fin 8} {r : Route} (h : legal r)
    (hc : accepts G i j r) {p : Bias (Fin 8)} (hp : (p j:ℝ)≤p i) : AtBias G p := by
  intro k a w hw
  have hh (b : Bool) : avg p (event G b) ≤ avg p (event r.rows b) :=
    moves_le hp (accepts_moves hc b)
  exact (min_le_min (mul_le_mul_of_nonneg_left (hh true) (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left (hh false) (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
     (stable r h p k a w hw)

theorem dichotomy {G : List Gate} (i j : Fin 8) (r s : Route)
    (hr : legal r) (hc : accepts G i j r) (hs : legal s) (hd : accepts G j i s) : Bounded G := by
  intro p
  rcases le_total (p j:ℝ) (p i) with h|h
  · exact via_order hr hc h
  exact via_order hs hd h
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Eight
