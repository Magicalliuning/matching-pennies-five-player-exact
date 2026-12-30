import EightEdgeWitData
import EightEdgeCerts
import EightEmbedding

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- Unified 5-nested extraction lemma for `checkSlice5` (covers ALL FIVE graphs `g1..g5` in one proof!). -/
lemma checkSlice5_extract {pb : PairTree8} {l1 l2 l3 l4 l5 : List ℕ} {h0 t0 wits : ℕ}
    (h : checkSlice5 pb l1 l2 l3 l4 l5 h0 t0 wits = true)
    {x1 x2 x3 x4 x5 : ℕ} (h1 : x1 ∈ l1) (h2 : x2 ∈ l2) (h3 : x3 ∈ l3) (h4 : x4 ∈ l4) (h5 : x5 ∈ l5) :
    ∃ wit < 128, checkOne8 pb (h0 &&& x1 &&& x2 &&& x3 &&& x4 &&& x5)
      (t0 &&& (ALL256 - x1) &&& (ALL256 - x2) &&& (ALL256 - x3) &&& (ALL256 - x4) &&& (ALL256 - x5)) wit = true := by
  unfold checkSlice5 at h
  have hgo5 : ∀ (xs : List ℕ) (h t w : ℕ),
      (checkSlice5.go5 pb h t xs w).1 = true →
      ∀ x ∈ xs, ∃ wit < 128, checkOne8 pb (h &&& x) (t &&& (ALL256 - x)) wit = true := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a r ih =>
      intro h t w hok x hx
      unfold checkSlice5.go5 at hok
      cases hc : checkOne8 pb (h &&& a) (t &&& (ALL256 - a)) (w &&& 127)
      · simp [hc] at hok
      · simp only [hc, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨w &&& 127, by rw [Nat.and_two_pow_sub_one_eq_mod w 7]; exact Nat.mod_lt _ (by decide), hc⟩
        · exact ih h t (w / 128) hok x hr
  have hgo4 : ∀ (xs : List ℕ) (h t w : ℕ),
      (checkSlice5.go4 pb l5 h t xs w).1 = true →
      ∀ x ∈ xs, ∀ y ∈ l5, ∃ wit < 128, checkOne8 pb (h &&& x &&& y) (t &&& (ALL256 - x) &&& (ALL256 - y)) wit = true := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a r ih =>
      intro h t w hok x hx y hy
      unfold checkSlice5.go4 at hok
      cases hc : (checkSlice5.go5 pb (h &&& a) (t &&& (ALL256 - a)) l5 w).1
      · simp [hc] at hok
      · simp only [hc, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hgo5 l5 _ _ w hc y hy
        · exact ih h t _ hok x hr y hy
  have hgo3 : ∀ (xs : List ℕ) (h t w : ℕ),
      (checkSlice5.go3 pb l4 l5 h t xs w).1 = true →
      ∀ x ∈ xs, ∀ y ∈ l4, ∀ z ∈ l5,
        ∃ wit < 128, checkOne8 pb (h &&& x &&& y &&& z) (t &&& (ALL256 - x) &&& (ALL256 - y) &&& (ALL256 - z)) wit = true := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a r ih =>
      intro h t w hok x hx y hy z hz
      unfold checkSlice5.go3 at hok
      cases hc : (checkSlice5.go4 pb l5 (h &&& a) (t &&& (ALL256 - a)) l4 w).1
      · simp [hc] at hok
      · simp only [hc, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hgo4 l4 _ _ w hc y hy z hz
        · exact ih h t _ hok x hr y hy z hz
  have hgo2 : ∀ (xs : List ℕ) (h t w : ℕ),
      (checkSlice5.go2 pb l3 l4 l5 h t xs w).1 = true →
      ∀ x ∈ xs, ∀ y ∈ l3, ∀ z ∈ l4, ∀ u ∈ l5,
        ∃ wit < 128, checkOne8 pb (h &&& x &&& y &&& z &&& u)
          (t &&& (ALL256 - x) &&& (ALL256 - y) &&& (ALL256 - z) &&& (ALL256 - u)) wit = true := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a r ih =>
      intro h t w hok x hx y hy z hz u hu
      unfold checkSlice5.go2 at hok
      cases hc : (checkSlice5.go3 pb l4 l5 (h &&& a) (t &&& (ALL256 - a)) l3 w).1
      · simp [hc] at hok
      · simp only [hc, ↓reduceIte] at hok
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hgo3 l3 _ _ w hc y hy z hz u hu
        · exact ih h t _ hok x hr y hy z hz u hu
  have hgo1 : ∀ (xs : List ℕ) (h t w : ℕ),
      checkSlice5.go1 pb l2 l3 l4 l5 h t xs w = true →
      ∀ x ∈ xs, ∀ y ∈ l2, ∀ z ∈ l3, ∀ u ∈ l4, ∀ v ∈ l5,
        ∃ wit < 128, checkOne8 pb (h &&& x &&& y &&& z &&& u &&& v)
          (t &&& (ALL256 - x) &&& (ALL256 - y) &&& (ALL256 - z) &&& (ALL256 - u) &&& (ALL256 - v)) wit = true := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons a r ih =>
      intro h t w hok x hx y hy z hz u hu v hv
      unfold checkSlice5.go1 at hok; simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hgo2 l2 _ _ w hok.1 y hy z hz u hu v hv
      · exact ih h t _ hok.2 x hr y hy z hz u hu v hv
  exact hgo1 l1 h0 t0 wits h x1 h1 x2 h2 x3 h3 x4 h4 x5 h5

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
