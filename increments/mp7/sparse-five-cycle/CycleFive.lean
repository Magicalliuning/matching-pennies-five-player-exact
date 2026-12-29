import LeafPeel
import SupportBinary

/-! Exact upper bound `H * T ≤ 17/1000` for every strategy on the 5-cycle `C_5`
(with arbitrary private crossing dice), eliminating `C_5` for all odd n = 5 + 2k ≥ 5,
pushing the 5-player witness edge bound in SignedPair.Witness to ≥ 6 (with min deg ≥ 2),
and pushing the 7-player minimal-live counterexample bound to ≥ 7 live edges. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.CycleFive
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
noncomputable section

/-! ## 1. Elementary algebraic bounds for C_5 canonical patterns -/

/-- The symmetric C_5 objective `s^5 (1-s)^3 (1 + 3s + s^2) ≤ 17/1000` on `[0, 1]`. -/
lemma c5_poly_1d_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s ^ 5 * (1 - s) ^ 3 * (1 + 3 * s + s ^ 2) ≤ 17 / 1000 := by
  let f : ℝ → ℝ := fun x => x ^ 5 * (1 - x) ^ 3 * (1 + 3 * x + x ^ 2)
  let q : ℝ → ℝ := fun x => 1 + 2 * x - 4 * x ^ 2 - 2 * x ^ 3
  have hderiv (x : ℝ) : HasDerivAt f (5 * x ^ 4 * (1 - x) ^ 2 * q x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 5) (5 * x ^ 4) x := hasDerivAt_pow 5 x
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (-(3 * (1 - x) ^ 2)) x := by
      have hh : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
      exact (hh.pow 3).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y : ℝ => 1 + 3 * y + y ^ 2) (3 + 2 * x) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + 3 * y) 3 x :=
        ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 3)).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by ring)
      exact ha.add hb
    exact ((h1.mul h2).mul h3).congr_deriv (by dsimp [q]; ring)
  have hq_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 66 / 100) : 0 ≤ q x := by
    have hc : q (66 / 100) = 1 + 2 * (66 / 100) - 4 * (66 / 100) ^ 2 - 2 * (66 / 100) ^ 3 := rfl
    have hid : q x = (1 - x / (66 / 100)) * 1 + (x / (66 / 100)) * q (66 / 100) +
        x * (66 / 100 - x) * (4 + 2 * (66 / 100) + 2 * x) := by dsimp [q]; ring
    have h1 : 0 ≤ q (66 / 100) := by norm_num [q]
    have h2 : 0 ≤ 1 - x / (66 / 100) := by linarith
    have h3 : 0 ≤ x / (66 / 100) := by positivity
    have h4 : 0 ≤ x * (66 / 100 - x) * (4 + 2 * (66 / 100) + 2 * x) := by
      exact mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) (by linarith)
    linarith only [hid, mul_nonneg h2 (zero_le_one : (0 : ℝ) ≤ 1), mul_nonneg h3 h1, h4]
  have hq_neg {x : ℝ} (hx0 : 661 / 1000 ≤ x) (hx1 : x ≤ 1) : q x ≤ 0 := by
    have h1 : q (661 / 1000) ≤ 0 := by norm_num [q]
    have hid : q (661 / 1000) - q x =
        (x - 661 / 1000) * (2 * (x ^ 2 + (661 / 1000) * x + (661 / 1000) ^ 2) +
          4 * (x + 661 / 1000) - 2) := by dsimp [q]; ring
    have h2 : 0 ≤ 2 * (x ^ 2 + (661 / 1000) * x + (661 / 1000) ^ 2) +
        4 * (x + 661 / 1000) - 2 := by nlinarith only [hx0]
    linarith only [h1, hid, mul_nonneg (sub_nonneg.mpr hx0) h2]
  by_cases hlo : s ≤ 66 / 100
  · have hmono : MonotoneOn f (Set.Icc 0 (66 / 100)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          have hI : x ∈ Set.Icc (0 : ℝ) (66 / 100) := interior_subset hx
          exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hq_pos hI.1 hI.2))
    exact (hmono ⟨hs.1, hlo⟩ ⟨by norm_num, le_rfl⟩ hlo).trans (by norm_num [f])
  by_cases hhi : 661 / 1000 ≤ s
  · have hanti : AntitoneOn f (Set.Icc (661 / 1000) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          have hI : x ∈ Set.Icc (661 / 1000 : ℝ) 1 := interior_subset hx
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by positivity) (sq_nonneg _)) (hq_neg hI.1 hI.2))
    exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hhi, hs.2⟩ hhi).trans (by norm_num [f])
  · push Not at hlo hhi
    have h1 : s ^ 5 ≤ (661 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ hs.1 hhi.le 5
    have h2 : (1 - s) ^ 3 ≤ (34 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (by linarith) 3
    have h3 : 1 + 3 * s + s ^ 2 ≤ 1 + 3 * (661 / 1000 : ℝ) + (661 / 1000) ^ 2 := by
      nlinarith only [hs.1, hhi]
    have hm1 := mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hs.2) 3) (by positivity)
    have hm2 := mul_le_mul hm1 h3 (by nlinarith only [hs.1]) (by positivity)
    exact hm2.trans (by norm_num)

def c5H_AAAAA (p : Fin 5 → ℝ) : ℝ := ∏ i : Fin 5, p i

def c5T_AAAAA (p : Fin 5 → ℝ) : ℝ :=
  (∏ i : Fin 5, (1 - p i)) +
  (∑ i : Fin 5, p i * ∏ j ∈ Finset.univ.erase i, (1 - p j)) +
  (∑ i : Fin 5, p i * p (i + 2) * ∏ j ∈ (Finset.univ.erase i).erase (i + 2), (1 - p j))

lemma c5T_AAAAA_expand (p : Fin 5 → ℝ) :
    c5T_AAAAA p =
      (1 - p 0) * (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      p 0 * (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * p 2 * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * (1 - p 2) * (1 - p 3) * p 4 +
      p 0 * (1 - p 1) * p 2 * (1 - p 3) * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * (1 - p 1) * p 2 * (1 - p 3) * p 4 +
      p 0 * (1 - p 1) * (1 - p 2) * p 3 * (1 - p 4) +
      (1 - p 0) * p 1 * (1 - p 2) * (1 - p 3) * p 4 := by
  unfold c5T_AAAAA
  rw [Fin.prod_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  have e0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
  have e4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
  have e02 : ({1, 2, 3, 4} : Finset (Fin 5)).erase (0 + 2) = {1, 3, 4} := by decide
  have e13 : ({0, 2, 3, 4} : Finset (Fin 5)).erase (1 + 2) = {0, 2, 4} := by decide
  have e24 : ({0, 1, 3, 4} : Finset (Fin 5)).erase (2 + 2) = {0, 1, 3} := by decide
  have e30 : ({0, 1, 2, 4} : Finset (Fin 5)).erase (3 + 2) = {1, 2, 4} := by decide
  have e41 : ({0, 1, 2, 3} : Finset (Fin 5)).erase (4 + 2) = {0, 2, 3} := by decide
  rw [e0, e1, e2, e3, e4, e02, e13, e24, e30, e41]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    show (0 : Fin 5) + 2 = 2 by decide, show (1 : Fin 5) + 2 = 3 by decide,
    show (2 : Fin 5) + 2 = 4 by decide, show (3 : Fin 5) + 2 = 0 by decide,
    show (4 : Fin 5) + 2 = 1 by decide]
  ring

lemma c5T_shift (p : Fin 5 → ℝ) (k : Fin 5) :
    c5T_AAAAA (fun i => p (i + k)) = c5T_AAAAA p := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · simp only [c5T_AAAAA_expand, add_zero]
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 1 = 1 by decide,
      show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
      show (3 : Fin 5) + 1 = 4 by decide, show (4 : Fin 5) + 1 = 0 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 2 = 2 by decide,
      show (1 : Fin 5) + 2 = 3 by decide, show (2 : Fin 5) + 2 = 4 by decide,
      show (3 : Fin 5) + 2 = 0 by decide, show (4 : Fin 5) + 2 = 1 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 3 = 3 by decide,
      show (1 : Fin 5) + 3 = 4 by decide, show (2 : Fin 5) + 3 = 0 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, show (4 : Fin 5) + 3 = 2 by decide]; ring
  · simp only [c5T_AAAAA_expand, show (0 : Fin 5) + 4 = 4 by decide,
      show (1 : Fin 5) + 4 = 0 by decide, show (2 : Fin 5) + 4 = 1 by decide,
      show (3 : Fin 5) + 4 = 2 by decide, show (4 : Fin 5) + 4 = 3 by decide]; ring

lemma c5H_shift (p : Fin 5 → ℝ) (k : Fin 5) :
    c5H_AAAAA (fun i => p (i + k)) = c5H_AAAAA p := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · simp only [c5H_AAAAA, Fin.prod_univ_five, add_zero]
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 1 = 1 by decide,
      show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
      show (3 : Fin 5) + 1 = 4 by decide, show (4 : Fin 5) + 1 = 0 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 2 = 2 by decide,
      show (1 : Fin 5) + 2 = 3 by decide, show (2 : Fin 5) + 2 = 4 by decide,
      show (3 : Fin 5) + 2 = 0 by decide, show (4 : Fin 5) + 2 = 1 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 3 = 3 by decide,
      show (1 : Fin 5) + 3 = 4 by decide, show (2 : Fin 5) + 3 = 0 by decide,
      show (3 : Fin 5) + 3 = 1 by decide, show (4 : Fin 5) + 3 = 2 by decide]; ring
  · simp only [c5H_AAAAA, Fin.prod_univ_five, show (0 : Fin 5) + 4 = 4 by decide,
      show (1 : Fin 5) + 4 = 0 by decide, show (2 : Fin 5) + 4 = 1 by decide,
      show (3 : Fin 5) + 4 = 2 by decide, show (4 : Fin 5) + 4 = 3 by decide]; ring

lemma c5_aaaaa_bound (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    c5H_AAAAA p * c5T_AAAAA p ≤ 17 / 1000 := by
  let K : Set (Fin 5 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let F : (Fin 5 → ℝ) → ℝ := fun q => c5H_AAAAA q * c5T_AAAAA q
  have hcont : Continuous F := by
    have hH : Continuous c5H_AAAAA := by
      unfold c5H_AAAAA; exact continuous_finsetProd _ fun i _ => continuous_apply i
    have hT : Continuous c5T_AAAAA := by
      rw [show c5T_AAAAA = _ from funext c5T_AAAAA_expand]
      fun_prop
    exact hH.mul hT
  obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn ⟨p, fun i _ => hp i⟩ hcont.continuousOn
  have hq (i : Fin 5) : q i ∈ Set.Icc (0 : ℝ) 1 := hqK i (Set.mem_univ i)
  refine (hmax (fun i _ => hp i)).trans ?_
  change F q ≤ 17 / 1000
  by_cases h0 : ∃ i : Fin 5, q i = 0
  · obtain ⟨i, hi⟩ := h0
    have hHz : c5H_AAAAA q = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [F, hHz]; norm_num
  by_cases h1 : ∃ i : Fin 5, q i = 1
  · obtain ⟨k, hk⟩ := h1
    let r : Fin 5 → ℝ := fun i => q (i + k)
    have hr (i : Fin 5) : r i ∈ Set.Icc (0 : ℝ) 1 := hq (i + k)
    have hr0 : r 0 = 1 := by simpa [r] using hk
    have hFr : F q = F r := by dsimp [F]; rw [← c5H_shift q k, ← c5T_shift q k]
    rw [hFr]
    dsimp [F]
    rw [show c5H_AAAAA r = r 1 * r 2 * r 3 * r 4 by simp [c5H_AAAAA, Fin.prod_univ_five, hr0]]
    rw [c5T_AAAAA_expand, hr0]
    have heq : (r 1 * r 2 * r 3 * r 4) *
        ((1 - 1) * (1 - r 1) * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         1 * (1 - r 1) * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * (1 - r 3) * (1 - r 4) +
         (1 - 1) * (1 - r 1) * r 2 * (1 - r 3) * (1 - r 4) +
         (1 - 1) * (1 - r 1) * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * (1 - r 1) * (1 - r 2) * (1 - r 3) * r 4 +
         1 * (1 - r 1) * r 2 * (1 - r 3) * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * (1 - r 1) * r 2 * (1 - r 3) * r 4 +
         1 * (1 - r 1) * (1 - r 2) * r 3 * (1 - r 4) +
         (1 - 1) * r 1 * (1 - r 2) * (1 - r 3) * r 4) =
        (r 1 * (1 - r 1)) * (r 4 * (1 - r 4)) * (r 2 * r 3 * (1 - r 2 * r 3)) := by ring
    rw [heq]
    have b1 : r 1 * (1 - r 1) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * r 1 - 1)]
    have b4 : r 4 * (1 - r 4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * r 4 - 1)]
    have b23 : r 2 * r 3 * (1 - r 2 * r 3) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (r 2 * r 3) - 1)]
    have m1 := mul_le_mul b1 b4 (mul_nonneg (hr 4).1 (sub_nonneg.mpr (hr 4).2)) (by norm_num)
    have m2 := mul_le_mul m1 b23
      (mul_nonneg (mul_nonneg (hr 2).1 (hr 3).1) (sub_nonneg.mpr (mul_le_one₀ (hr 2).2 (hr 3).1 (hr 3).2)))
      (by norm_num)
    exact m2.trans (by norm_num)
  push Not at h0 h1
  have hpos (i : Fin 5) : 0 < q i := (hq i).1.lt_of_ne' (h0 i)
  have hlt1 (i : Fin 5) : q i < 1 := (hq i).2.lt_of_ne (h1 i)
  -- Interior optimality: moving (r 0, r 1) to (r 0 * (1 - ε), r 1 / (1 - ε)) preserves H.
  have hbal_zero (r : Fin 5 → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
      (hrmax : ∀ s ∈ K, F s ≤ F r) : r 4 * r 0 ≤ r 2 * r 1 := by
    by_contra! hgt
    let ε : ℝ := min (1 / 2) (min ((1 - r 1) / 2) ((r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0)))
    have hε0 : 0 < ε := by
      have h1' : 0 < (1 - r 1) / 2 := by linarith only [(hr 1).2]
      have h2' : 0 < (r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0) :=
        div_pos (sub_pos.mpr hgt) (mul_pos (mul_pos (by norm_num) (hr 4).1) (hr 0).1)
      exact lt_min (by norm_num) (lt_min h1' h2')
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_r1 : ε ≤ (1 - r 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_gap : ε ≤ (r 4 * r 0 - r 2 * r 1) / (2 * r 4 * r 0) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1mε : 0 < 1 - ε := by linarith
    let s : Fin 5 → ℝ := ![r 0 * (1 - ε), r 1 / (1 - ε), r 2, r 3, r 4]
    have hsK : s ∈ K := by
      intro i _
      fin_cases i
      · exact ⟨mul_nonneg (hr 0).1.le h1mε.le,
          (mul_le_of_le_one_right (hr 0).1.le (by linarith)).trans (hr 0).2.le⟩
      · refine ⟨div_nonneg (hr 1).1.le h1mε.le, (div_le_one h1mε).mpr ?_⟩
        linarith only [hε_r1, (hr 1).2]
      · exact ⟨(hr 2).1.le, (hr 2).2.le⟩
      · exact ⟨(hr 3).1.le, (hr 3).2.le⟩
      · exact ⟨(hr 4).1.le, (hr 4).2.le⟩
    have hHs : c5H_AAAAA s = c5H_AAAAA r := by
      dsimp only [c5H_AAAAA]
      rw [Fin.prod_univ_five, Fin.prod_univ_five]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1mε.ne']
    have hHpos : 0 < c5H_AAAAA r := by
      simp only [c5H_AAAAA, Fin.prod_univ_five]
      exact mul_pos (mul_pos (mul_pos (mul_pos (hr 0).1 (hr 1).1) (hr 2).1) (hr 3).1) (hr 4).1
    have hTdiff : c5T_AAAAA s - c5T_AAAAA r =
        (1 - r 3) * (ε / (1 - ε)) * ((1 - ε) * r 4 * r 0 - r 2 * r 1) := by
      rw [c5T_AAAAA_expand, c5T_AAAAA_expand]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h1mε.ne']
      ring
    have hterm : 0 < (1 - ε) * r 4 * r 0 - r 2 * r 1 := by
      have hmul := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (hr 4).1) (hr 0).1)).mp hε_gap
      linarith only [hmul, sub_pos.mpr hgt]
    have hTlt : c5T_AAAAA r < c5T_AAAAA s := by
      have hpos_d : 0 < (1 - r 3) * (ε / (1 - ε)) * ((1 - ε) * r 4 * r 0 - r 2 * r 1) :=
        mul_pos (mul_pos (sub_pos.mpr (hr 3).2) (div_pos hε0 h1mε)) hterm
      linarith only [hTdiff, hpos_d]
    have hFlt : F r < F s := by
      dsimp [F]; rw [hHs]
      exact mul_lt_mul_of_pos_left hTlt hHpos
    exact hFlt.not_ge (hrmax s hsK)
  have hbal_le (k : Fin 5) : q (k + 4) * q k ≤ q (k + 2) * q (k + 1) := by
    let r : Fin 5 → ℝ := fun i => q (i + k)
    have hr : ∀ i, 0 < r i ∧ r i < 1 := fun i => ⟨hpos _, hlt1 _⟩
    have hrmax : ∀ s ∈ K, F s ≤ F r := by
      intro s hsK
      let s' : Fin 5 → ℝ := fun i => s (i + (-k))
      have hs'K : s' ∈ K := fun i _ => hsK (i + (-k)) (Set.mem_univ _)
      have hFeq : F s' = F s := by
        dsimp [F]
        rw [c5H_shift s (-k), c5T_shift s (-k)]
      have hFr : F r = F q := by dsimp [F]; rw [c5H_shift, c5T_shift]
      rw [← hFeq, hFr]
      exact hmax hs'K
    have h := hbal_zero r hr hrmax
    simpa [r, add_comm] using h
  have h01 : q 4 * q 0 ≤ q 2 * q 1 := by simpa using hbal_le 0
  have h12 : q 0 * q 1 ≤ q 3 * q 2 := by simpa using hbal_le 1
  have h23 : q 1 * q 2 ≤ q 4 * q 3 := by simpa using hbal_le 2
  have h34 : q 2 * q 3 ≤ q 0 * q 4 := by simpa using hbal_le 3
  have h40 : q 3 * q 4 ≤ q 1 * q 0 := by simpa using hbal_le 4
  -- Cyclic chain of inequalities forces all 5 products equal, hence all q i equal!
  have e40 : q 4 * q 0 = q 2 * q 1 := by linarith only [h01, h34, h12, h40, h23]
  have e01 : q 0 * q 1 = q 3 * q 2 := by linarith only [h01, h34, h12, h40, h23]
  have e12 : q 1 * q 2 = q 4 * q 3 := by linarith only [h01, h34, h12, h40, h23]
  have e23 : q 2 * q 3 = q 0 * q 4 := by linarith only [h01, h34, h12, h40, h23]
  have e34 : q 3 * q 4 = q 1 * q 0 := by linarith only [h01, h34, h12, h40, h23]
  have eq14 : q 1 = q 4 := mul_left_cancel₀ (hpos 0).ne' (by linarith only [e01, e23])
  have eq20 : q 2 = q 0 := mul_left_cancel₀ (hpos 1).ne' (by linarith only [e12, e34])
  have eq31 : q 3 = q 1 := mul_left_cancel₀ (hpos 2).ne' (by linarith only [e23, e40])
  have eq42 : q 4 = q 2 := mul_left_cancel₀ (hpos 3).ne' (by linarith only [e34, e01])
  let s : ℝ := q 0
  have hq0 : q 0 = s := rfl
  have hq2 : q 2 = s := eq20
  have hq4 : q 4 = s := eq42.trans eq20
  have hq1 : q 1 = s := eq14.trans hq4
  have hq3 : q 3 = s := eq31.trans hq1
  have hq_prod : c5H_AAAAA q = s ^ 5 := by
    simp [c5H_AAAAA, Fin.prod_univ_five, hq0, hq1, hq2, hq3, hq4]; ring
  dsimp only [F]
  rw [hq_prod, c5T_AAAAA_expand, hq0, hq1, hq2, hq3, hq4]
  have heq : s ^ 5 * ((1 - s) * (1 - s) * (1 - s) * (1 - s) * (1 - s) +
      s * (1 - s) * (1 - s) * (1 - s) * (1 - s) +
      (1 - s) * s * (1 - s) * (1 - s) * (1 - s) +
      (1 - s) * (1 - s) * s * (1 - s) * (1 - s) +
      (1 - s) * (1 - s) * (1 - s) * s * (1 - s) +
      (1 - s) * (1 - s) * (1 - s) * (1 - s) * s +
      s * (1 - s) * s * (1 - s) * (1 - s) +
      (1 - s) * s * (1 - s) * s * (1 - s) +
      (1 - s) * (1 - s) * s * (1 - s) * s +
      s * (1 - s) * (1 - s) * s * (1 - s) +
      (1 - s) * s * (1 - s) * (1 - s) * s) =
      s ^ 5 * (1 - s) ^ 3 * (1 + 3 * s + s ^ 2) := by ring
  rw [heq]
  exact c5_poly_1d_le (hq 0)

lemma c5_aaaao_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p3 * p4) * ((1 - p3) * (1 - p4) * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) ≤ 17 / 1000 := by
  have h3' : p3 * (1 - p3) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p3 - 1)]
  have h4' : p4 * (1 - p4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p4 - 1)]
  have hcore : p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2)) ≤ 1 / 4 := by
    let t : ℝ := p0 * p2
    have ht0 : 0 ≤ t := mul_nonneg h0.1 h2.1
    have ht1 : t ≤ 1 := mul_le_one₀ h0.2 h2.1 h2.2
    let s : ℝ := Real.sqrt t
    have hs0 : 0 ≤ s := Real.sqrt_nonneg t
    have hs1 : s ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    have hss : s ^ 2 = t := Real.sq_sqrt ht0
    have ham : 2 * s ≤ p0 + p2 := by
      have hsq : 0 ≤ (Real.sqrt p0 - Real.sqrt p2) ^ 2 := sq_nonneg _
      have hsm : Real.sqrt p0 * Real.sqrt p2 = s := (Real.sqrt_mul h0.1 p2).symm
      nlinarith only [hsq, hsm, Real.sq_sqrt h0.1, Real.sq_sqrt h2.1]
    have hq02 : (1 - p0) * (1 - p2) ≤ (1 - s) ^ 2 := by
      nlinarith only [ham, hss]
    have hstep1 : p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2)) ≤
        t * p1 * ((1 - p1) + (1 - s) ^ 2 * p1) := by
      have hmul := mul_le_mul_of_nonneg_left hq02 h1.1
      have hadd := mul_le_mul_of_nonneg_left (add_le_add_left hmul (1 - p1)) (mul_nonneg ht0 h1.1)
      linarith only [hadd]
    have hstep2 : t * p1 * ((1 - p1) + (1 - s) ^ 2 * p1) =
        s * (s * p1 * (1 - s * (2 - s) * p1)) := by
      rw [← hss]; ring
    have hstep3 : s * (s * p1 * (1 - s * (2 - s) * p1)) ≤
        (s * (2 - s) * p1) * (1 - s * (2 - s) * p1) := by
      have hpos1 : 0 ≤ s * p1 := mul_nonneg hs0 h1.1
      have hpos2 : 0 ≤ 1 - s * (2 - s) * p1 := by
        have hle1 : s * (2 - s) ≤ 1 := by linarith only [sq_nonneg (s - 1)]
        have hle2 : s * (2 - s) * p1 ≤ 1 :=
          mul_le_one₀ hle1 h1.1 h1.2
        linarith only [hle2]
      have hle : s ≤ 2 - s := by linarith only [hs1]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle h1.1) hpos2
      have := mul_le_mul_of_nonneg_left hmul hs0
      linarith only [this]
    have hstep4 : (s * (2 - s) * p1) * (1 - s * (2 - s) * p1) ≤ 1 / 4 := by
      linarith only [sq_nonneg (2 * (s * (2 - s) * p1) - 1)]
    exact hstep1.trans ((hstep2 ▸ hstep3).trans hstep4)
  have heq : (p0 * p1 * p2 * p3 * p4) * ((1 - p3) * (1 - p4) * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) =
      (p3 * (1 - p3)) * (p4 * (1 - p4)) * (p0 * p1 * p2 * ((1 - p1) + (1 - p0) * p1 * (1 - p2))) := by ring
  rw [heq]
  have m1 := mul_le_mul h3' h4' (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m2 := mul_le_mul m1 hcore
    (mul_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h2.1)
      (add_nonneg (sub_nonneg.mpr h1.2)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.2) h1.1) (sub_nonneg.mpr h2.2))))
    (by norm_num)
  exact m2.trans (by norm_num)

lemma c5_aaaoo_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p4) * ((1 - p2) * (1 - p3) * (1 - p4) * (1 - p0 * p1)) ≤ 17 / 1000 := by
  have h2' : p2 * (1 - p2) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p2 - 1)]
  have h4' : p4 * (1 - p4) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * p4 - 1)]
  have h01' : (p0 * p1) * (1 - p0 * p1) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (p0 * p1) - 1)]
  have heq : (p0 * p1 * p2 * p4) * ((1 - p2) * (1 - p3) * (1 - p4) * (1 - p0 * p1)) =
      (1 - p3) * ((p2 * (1 - p2)) * (p4 * (1 - p4)) * ((p0 * p1) * (1 - p0 * p1))) := by ring
  rw [heq]
  have m1 := mul_le_mul h2' h4' (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m2 := mul_le_mul m1 h01'
    (mul_nonneg (mul_nonneg h0.1 h1.1) (sub_nonneg.mpr (mul_le_one₀ h0.2 h1.1 h1.2))) (by norm_num)
  have m3 := mul_le_of_le_one_left (mul_nonneg
    (mul_nonneg (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)) (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)))
    (mul_nonneg (mul_nonneg h0.1 h1.1) (sub_nonneg.mpr (mul_le_one₀ h0.2 h1.1 h1.2))))
    (sub_le_self _ h3.1)
  exact (m3.trans m2).trans (by norm_num)

lemma c5_aaoao_bound (p0 p1 p2 p3 p4 : ℝ)
    (h0 : p0 ∈ Set.Icc (0 : ℝ) 1) (h1 : p1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : p2 ∈ Set.Icc (0 : ℝ) 1) (h3 : p3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : p4 ∈ Set.Icc (0 : ℝ) 1) :
    (p0 * p1 * p2 * p3 * p4) * ((1 - p1) * (1 - p2) * (1 - p3) * (1 - p4)) ≤ 17 / 1000 := by
  have b (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * x - 1)]
  have heq : (p0 * p1 * p2 * p3 * p4) * ((1 - p1) * (1 - p2) * (1 - p3) * (1 - p4)) =
      p0 * ((p1 * (1 - p1)) * (p2 * (1 - p2)) * (p3 * (1 - p3)) * (p4 * (1 - p4))) := by ring
  rw [heq]
  have m1 := mul_le_mul (b p1) (b p2) (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)) (by norm_num)
  have m2 := mul_le_mul m1 (b p3) (mul_nonneg h3.1 (sub_nonneg.mpr h3.2)) (by norm_num)
  have m3 := mul_le_mul m2 (b p4) (mul_nonneg h4.1 (sub_nonneg.mpr h4.2)) (by norm_num)
  have m0 := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg h1.1 (sub_nonneg.mpr h1.2))
      (mul_nonneg h2.1 (sub_nonneg.mpr h2.2)))
      (mul_nonneg h3.1 (sub_nonneg.mpr h3.2)))
      (mul_nonneg h4.1 (sub_nonneg.mpr h4.2))) h0.2
  exact (m0.trans m3).trans (by norm_num)

/-! ## 2. Classification of pure 5-cycle binary profiles -/

private lemma mono_bool2_cases' (g : Bool → Bool → Bool)
    (hm : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g a b = true → g a' b' = true) :
    (∀ a b, g a b = false) ∨ (∀ a b, g a b = true) ∨
    (∀ a b, g a b = a) ∨ (∀ a b, g a b = b) ∨
    (∀ a b, g a b = (a && b)) ∨ (∀ a b, g a b = (a || b)) := by
  have h00_01 := hm false false false true (fun h => h) (fun h => by cases h)
  have h00_10 := hm false true false false (fun h => by cases h) (fun h => h)
  have h01_11 := hm false true true true (fun h => by cases h) (fun h => h)
  have h10_11 := hm true true false true (fun h => h) (fun h => by cases h)
  cases g00 : g false false <;> cases g01 : g false true <;>
    cases g10 : g true false <;> cases g11 : g true true
  · exact .inl fun a b => by cases a <;> cases b <;> assumption
  · exact .inr (.inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simp [g10, g11] at h10_11)
  · exact .inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))
  · exact False.elim (by simp [g01, g11] at h01_11)
  · exact .inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])))
  · exact False.elim (by simp [g01, g11] at h01_11)
  · exact .inr (.inr (.inr (.inr (.inr fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g01] at h00_01)
  · exact False.elim (by simp [g00, g10] at h00_10)
  · exact False.elim (by simp [g00, g10] at h00_10)
  · exact False.elim (by simp [g10, g11] at h10_11)
  · exact .inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])

private def cEdge5 (i : Fin 5) : Die 5 := ⟨{i, i + 1}, Finset.card_pair (by fin_cases i <;> decide)⟩

private def c5Edges : Finset (Die 5) := Finset.univ.image cEdge5

private def out5 (b : Fin 5 → Bool) : Outcome 5 :=
  fun d => if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
    else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3
    else if d = cEdge5 4 then b 4 else false

private lemma cEdge5_inj : Function.Injective cEdge5 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Subtype.val h; simp [cEdge5] at this; revert this; decide)

private def gate (isOr : Bool) (a b : Bool) : Bool := if isOr then a || b else a && b

private def h5Gate (p : Fin 5 → ℝ) (o : Fin 5 → Bool) : ℝ :=
  ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
    ∏ i : Fin 5, if gate (o i) (b (i + 4)) (b i) then (1 : ℝ) else 0

private def t5Gate (p : Fin 5 → ℝ) (o : Fin 5 → Bool) : ℝ :=
  ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
    ∏ i : Fin 5, if gate (o i) (b (i + 4)) (b i) then (0 : ℝ) else 1

private lemma gate_shift (p : Fin 5 → ℝ) (o : Fin 5 → Bool) (k : Fin 5) :
    h5Gate (fun i => p (i + k)) (fun i => o (i + k)) = h5Gate p o ∧
    t5Gate (fun i => p (i + k)) (fun i => o (i + k)) = t5Gate p o := by
  let e : (Fin 5 → Bool) ≃ (Fin 5 → Bool) := Equiv.piCongrLeft' (fun _ => Bool) (Equiv.addRight k)
  have hprod (b : Fin 5 → Bool) :
      (∏ i : Fin 5, if b (i + k) then p (i + k) else 1 - p (i + k)) =
      ∏ i : Fin 5, if b i then p i else 1 - p i :=
    Equiv.prod_comp (Equiv.addRight k) (fun i => if b i then p i else 1 - p i)
  have hg (b : Fin 5 → Bool) (f : Bool → ℝ) :
      (∏ i : Fin 5, f (gate (o (i + k)) (b (i + 4 + k)) (b (i + k)))) =
      ∏ i : Fin 5, f (gate (o i) (b (i + 4)) (b i)) := by
    have := Equiv.prod_comp (Equiv.addRight k) (fun i => f (gate (o i) (b (i + 4)) (b i)))
    rw [← this]
    apply Finset.prod_congr rfl; intro i _
    have harg : i + 4 + k = i + k + 4 := by abel
    simp [harg]
  constructor
  · unfold h5Gate
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro b _
    have he (i : Fin 5) : e.symm b i = b (i + k) := by
      simp [e, Equiv.piCongrLeft'_symm_apply]
    simp_rw [he]
    rw [hprod b, hg b (fun x => if x then 1 else 0)]
  · unfold t5Gate
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl; intro b _
    have he (i : Fin 5) : e.symm b i = b (i + k) := by
      simp [e, Equiv.piCongrLeft'_symm_apply]
    simp_rw [he]
    rw [hprod b, hg b (fun x => if x then 0 else 1)]

private lemma gate_dual (p : Fin 5 → ℝ) (o : Fin 5 → Bool) :
    h5Gate (fun i => 1 - p i) (fun i => !(o i)) = t5Gate p o ∧
    t5Gate (fun i => 1 - p i) (fun i => !(o i)) = h5Gate p o := by
  let e : (Fin 5 → Bool) ≃ (Fin 5 → Bool) :=
    Equiv.piCongrRight fun _ => ⟨not, not, Bool.not_not, Bool.not_not⟩
  have he (b : Fin 5 → Bool) (i : Fin 5) : e b i = !(b i) := rfl
  have hprob (b : Fin 5 → Bool) :
      (∏ i : Fin 5, if !(b i) then 1 - p i else 1 - (1 - p i)) =
      ∏ i : Fin 5, if b i then p i else 1 - p i := by
    apply Finset.prod_congr rfl; intro i _; cases b i <;> simp
  have hgd (x y z : Bool) : gate (!x) (!y) (!z) = !(gate x y z) := by
    cases x <;> cases y <;> cases z <;> rfl
  constructor
  · unfold h5Gate t5Gate
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [he]
    rw [hprob b]
    congr 1; apply Finset.prod_congr rfl; intro i _
    rw [hgd]; cases gate (o i) (b (i + 4)) (b i) <;> rfl
  · unfold t5Gate h5Gate
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro b _
    simp_rw [he]
    rw [hprob b]
    congr 1; apply Finset.prod_congr rfl; intro i _
    rw [hgd]; cases gate (o i) (b (i + 4)) (b i) <;> rfl

/-- Evaluate a single bit-vector sum using independence of the 5 Boolean coordinates. -/
private lemma sum_bool5 (F : (Fin 5 → Bool) → ℝ) :
    ∑ b : Fin 5 → Bool, F b =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        F ![b0, b1, b2, b3, b4] := by
  let e : Bool × Bool × Bool × Bool × Bool ≃ (Fin 5 → Bool) :=
    { toFun := fun ⟨b0, b1, b2, b3, b4⟩ => ![b0, b1, b2, b3, b4]
      invFun := fun b => (b 0, b 1, b 2, b 3, b 4)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun b => funext fun i => by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e F]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma gate_canonical_bound (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (o : Fin 5 → Bool) : h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
  have b_aaaaa (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, false, false] *
      t5Gate q ![false, false, false, false, false] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, false, false] = c5H_AAAAA q := by
      unfold h5Gate; rw [sum_bool5]
      simp [c5H_AAAAA, Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, false, false, false] = c5T_AAAAA q := by
      unfold t5Gate; rw [sum_bool5, c5T_AAAAA_expand]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaaa_bound q hq
  have b_aaaao (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, false, true] *
      t5Gate q ![false, false, false, false, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, false, true] =
        q 0 * q 1 * q 2 * q 3 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, false, false, true] =
        (1 - q 3) * (1 - q 4) * ((1 - q 1) + (1 - q 0) * q 1 * (1 - q 2)) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaao_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have b_aaaoo (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, false, true, true] *
      t5Gate q ![false, false, false, true, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, false, true, true] =
        q 0 * q 1 * q 2 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    have hT : t5Gate q ![false, false, false, true, true] =
        (1 - q 2) * (1 - q 3) * (1 - q 4) * (1 - q 0 * q 1) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaaoo_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have b_aaoao (q : Fin 5 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
      h5Gate q ![false, false, true, false, true] *
      t5Gate q ![false, false, true, false, true] ≤ 17 / 1000 := by
    have hH : h5Gate q ![false, false, true, false, true] =
        q 0 * q 1 * q 2 * q 3 * q 4 := by
      unfold h5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]
    have hT : t5Gate q ![false, false, true, false, true] =
        (1 - q 1) * (1 - q 2) * (1 - q 3) * (1 - q 4) := by
      unfold t5Gate; rw [sum_bool5]
      simp [Fin.prod_univ_five, Fintype.sum_bool, gate]; ring
    rw [hH, hT]; exact c5_aaoao_bound (q 0) (q 1) (q 2) (q 3) (q 4) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)
  have hshift (k : Fin 5) (o' : Fin 5 → Bool) (he : ∀ i, o (i + k) = o' i)
      (hb : ∀ q, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → h5Gate q o' * t5Gate q o' ≤ 17 / 1000) :
      h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
    have ⟨h1, h2⟩ := gate_shift p o k
    rw [← h1, ← h2, show (fun i => o (i + k)) = o' from funext he]
    exact hb _ (fun i => hp (i + k))
  have hdual (k : Fin 5) (o' : Fin 5 → Bool) (he : ∀ i, (!(o (i + k))) = o' i)
      (hb : ∀ q, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) → h5Gate q o' * t5Gate q o' ≤ 17 / 1000) :
      h5Gate p o * t5Gate p o ≤ 17 / 1000 := by
    have ⟨h1, h2⟩ := gate_shift p o k
    have ⟨d1, d2⟩ := gate_dual (fun i => p (i + k)) (fun i => o (i + k))
    rw [← h1, ← h2, ← d2, ← d1, mul_comm, show (fun i => !(o (i + k))) = o' from funext he]
    exact hb _ (fun i => ⟨sub_nonneg.mpr (hp (i + k)).2, sub_le_self _ (hp (i + k)).1⟩)
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;> cases ho3 : o 3 <;> cases ho4 : o 4
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaaa
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 1 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hshift 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hshift 2 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaoao
  · exact hdual 3 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaoo
  · exact hdual 4 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaao
  · exact hdual 0 _ (fun i => by fin_cases i <;> simp [ho0, ho1, ho2, ho3, ho4]) b_aaaaa

/-- Any admissible binary 5-player profile supported on the 5 cycle edges satisfies `H * T ≤ 17/1000`. -/
theorem c5_bin_mul_le (q : Die 5 → I) (t : Table 5) (ht : Admissible t)
    (hlive : live q ⊆ c5Edges) :
    headPoly q t * tailPoly q t ≤ 17 / 1000 := by
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (b : Fin 5 → Bool) : Outcome 5 := fun d =>
    if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
    else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3
    else if d = cEdge5 4 then b 4 else z0 d
  have hbase_agree (z : Outcome 5) (hz : 0 < mass q z) :
      base (fun i => z (cEdge5 i)) = z := by
    funext d
    dsimp only [base]
    split_ifs with h0 h1 h2 h3 h4
    · rw [h0]
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    · by_contra hne
      have hd : d ∈ live q := difference hz0 hz hne
      have hc := hlive hd
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
      fin_cases i
      · exact h0 hi.symm
      · exact h1 hi.symm
      · exact h2 hi.symm
      · exact h3 hi.symm
      · exact h4 hi.symm
  let p : Fin 5 → ℝ := fun i => (q (cEdge5 i) : ℝ)
  have hp (i : Fin 5) : p i ∈ Set.Icc (0 : ℝ) 1 := (q (cEdge5 i)).property
  let patch (i : Fin 5) (a b : Bool) : Outcome 5 := fun d =>
    if d = cEdge5 (i + 4) then a else if d = cEdge5 i then b else z0 d
  let g (i : Fin 5) (a b : Bool) : Bool :=
    decide ((t i fun d => patch i a b d.val : ℝ) = 1)
  have hmem_pair (i : Fin 5) (d : SeenDie 5 i) :
      d.val ∈ c5Edges → d.val = cEdge5 (i + 4) ∨ d.val = cEdge5 i := by
    intro hd
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd
    have hi : i ∈ (cEdge5 j).val := hj ▸ d.property
    fin_cases i <;> fin_cases j <;> simp [cEdge5] at hi
    all_goals first | (left; exact hj.symm) | (right; exact hj.symm)
  have heval (i : Fin 5) (b : Fin 5 → Bool) :
      (t i fun d => base b d.val : ℝ) = if g i (b (i + 4)) (b i) then 1 else 0 := by
    have heq : (fun d : SeenDie 5 i => base b d.val) =
        (fun d : SeenDie 5 i => patch i (b (i + 4)) (b i) d.val) := by
      funext d
      by_cases hcyc : d.val ∈ c5Edges
      · rcases hmem_pair i d hcyc with h | h
        · rw [h]; fin_cases i <;> simp [base, patch, cEdge5_inj.eq_iff]
        · rw [h]; fin_cases i <;> simp [base, patch, cEdge5_inj.eq_iff]
      · have hn (j : Fin 5) : d.val ≠ cEdge5 j := fun h => hcyc (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp [base, patch, hn]
    rw [heq]
    rcases ht.2 i (fun d => patch i (b (i + 4)) (b i) d.val) with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  have hmono (i : Fin 5) : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g i a b = true → g i a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hm := ht.1 i
    have hle : (t i fun d => patch i a b d.val : ℝ) ≤ (t i fun d => patch i a' b' d.val : ℝ) := by
      apply hm
      intro d
      dsimp only [patch]
      split_ifs
      · cases h : a; exact Bool.false_le _; rw [ha h]
      · cases h : b; exact Bool.false_le _; rw [hb h]
      · exact le_rfl
    exact le_antisymm (t i _).property.2 (hg ▸ hle)
  have hmass_prod (b : Fin 5 → Bool) (z : Outcome 5) (hz : 0 < mass q z)
      (hcb : ∀ i, z (cEdge5 i) = b i) :
      mass q z = ∏ i : Fin 5, if b i then p i else 1 - p i := by
    rw [mass_at]
    have hsub : c5Edges ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hsub]
    have hrest : ∏ d ∈ Finset.univ \ c5Edges, prob (q d) (z d) = 1 := by
      apply Finset.prod_eq_one; intro d hd
      have hn : d ∉ live q := fun h => (Finset.mem_sdiff.mp hd).2 (hlive h)
      have hzd : z d = z0 d := Classical.byContradiction fun hne => hn (difference hz0 hz (Ne.symm hne))
      rw [mem_live] at hn; push Not at hn
      rcases (q d).property.1.eq_or_lt with h0 | h0
      · have : z d = false := by
          have := support.mp hz d; cases h : z d <;> simp [h, prob, ← h0] at this ⊢
        simp [this, prob, ← h0]
      · have h1 : (q d : ℝ) = 1 := le_antisymm (q d).property.2 (hn h0)
        have : z d = true := by
          have := support.mp hz d; cases h : z d <;> simp [h, prob, h1] at this ⊢
        simp [this, prob, h1]
    rw [hrest, one_mul, c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
    apply Finset.prod_congr rfl; intro i _
    rw [hcb i]; cases b i <;> simp [prob, p]
  have hsum_eq (bl : Bool) :
      avg q (fun z => ∏ i : Fin 5, face bl (t i fun d => z d.val)) =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, face bl (if g i (b (i + 4)) (b i) then (1 : I) else 0) := by
    unfold avg
    have hsplit : ∑ z : Outcome 5, mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) =
        ∑ b : Fin 5 → Bool, ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Outcome 5 => fun i => z (cEdge5 i))
        (fun _ _ => Finset.mem_univ _)]
    rw [hsplit]
    apply Finset.sum_congr rfl; intro b _
    have hterm : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
        mass q z * ∏ i : Fin 5, face bl (t i fun d => z d.val) =
        ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z * ∏ i : Fin 5, face bl (if g i (b (i + 4)) (b i) then (1 : I) else 0) := by
      apply Finset.sum_congr rfl; intro z hz
      rcases (mass_good q z).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      have hcb : (fun i => z (cEdge5 i)) = b := (Finset.mem_filter.mp hz).2
      have hbz : z = base b := by rw [← hcb]; exact (hbase_agree z hpos).symm
      congr 1; apply Finset.prod_congr rfl; intro i _
      have hev := heval i b
      rw [← hbz] at hev
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hev] <;> split <;> norm_num
    rw [hterm, ← Finset.sum_mul]
    congr 1
    by_cases hex : ∃ z : Outcome 5, 0 < mass q z ∧ (fun i => z (cEdge5 i)) = b
    · obtain ⟨z, hz, hcb⟩ := hex
      rw [Finset.sum_eq_single z]
      · exact hmass_prod b z hz (fun i => congrFun hcb i)
      · intro z' hz' hne
        rcases (mass_good q z').eq_or_lt with h0 | hpos
        · exact h0.symm
        exfalso; apply hne
        have hcb' : (fun i => z' (cEdge5 i)) = b := (Finset.mem_filter.mp hz').2
        rw [← hbase_agree z' hpos, ← hbase_agree z hz, hcb', hcb]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hcb⟩)).elim
    · push Not at hex
      have hzl : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass q z = 0 :=
        Finset.sum_eq_zero fun z hz =>
          le_antisymm (not_lt.mp fun hpos => hex z hpos (Finset.mem_filter.mp hz).2) (mass_good q z)
      rw [hzl]
      by_contra hne
      have hpos : ∀ i : Fin 5, 0 < (if b i then p i else 1 - p i) := by
        intro i
        have hnn : 0 ≤ (if b i then p i else 1 - p i) := by
          cases b i <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact sub_nonneg.mpr (hp i).2
          · exact (hp i).1
        refine hnn.lt_of_ne' fun h0 => hne ?_
        exact (Finset.prod_eq_zero (Finset.mem_univ i) h0).symm
      have hbm : 0 < mass q (base b) := by
        rw [mass_at, ← Finset.prod_sdiff (Finset.subset_univ c5Edges)]
        have h1 : 0 < ∏ d ∈ Finset.univ \ c5Edges, prob (q d) (base b d) := by
          apply Finset.prod_pos; intro d hd
          have hb_eq : base b d = z0 d := by
            have hnd (j : Fin 5) : d ≠ cEdge5 j := fun h =>
              (Finset.mem_sdiff.mp hd).2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
            simp [base, hnd]
          rw [hb_eq]; exact support.mp hz0 d
        have h2 : 0 < ∏ d ∈ c5Edges, prob (q d) (base b d) := by
          rw [c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
          apply Finset.prod_pos; intro i _
          have hbc : base b (cEdge5 i) = b i := by fin_cases i <;> simp [base, cEdge5_inj.eq_iff]
          rw [hbc]
          have hi := hpos i
          cases hbi : b i <;> simp [hbi, prob, p] at hi ⊢ <;> exact hi
        exact mul_pos h1 h2
      have hbc_all : (fun i => base b (cEdge5 i)) = b :=
        funext fun i => by fin_cases i <;> simp [base, cEdge5_inj.eq_iff]
      exact hex (base b) hbm hbc_all
  have hH_eq : headPoly q t =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, if g i (b (i + 4)) (b i) then (1 : ℝ) else 0 := by
    have h := hsum_eq true
    have hl : avg q (fun z => ∏ i : Fin 5, face true (t i fun d => z d.val)) = headPoly q t := by
      simp [avg, headPoly, face]
    rw [← hl, h]
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; simp [face]; split <;> norm_num
  have hT_eq : tailPoly q t =
      ∑ b : Fin 5 → Bool, (∏ i : Fin 5, if b i then p i else 1 - p i) *
        ∏ i : Fin 5, if g i (b (i + 4)) (b i) then (0 : ℝ) else 1 := by
    have h := hsum_eq false
    have hl : avg q (fun z => ∏ i : Fin 5, face false (t i fun d => z d.val)) = tailPoly q t := by
      simp [avg, tailPoly, face]
    rw [← hl, h]
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; simp [face]; split <;> norm_num
  -- Helper: bound H * T ≤ 1/64 if player k ignores one of its two cycle dice (uses 3 independent players!).
  have hdrop_bound (k : Fin 5) (c : Fin 5) (hc : c = k + 4 ∨ c = k)
      (hign : ∀ a a' b b' : Bool, (if c = k + 4 then b = b' else a = a') → g k a b = g k a' b') :
      headPoly q t * tailPoly q t ≤ 17 / 1000 := by
    -- Pick 3 players {k, k1, k2} whose read dice sets are pairwise disjoint.
    let k1 : Fin 5 := if c = k then k + 1 else k + 2
    let k2 : Fin 5 := if c = k then k + 3 else k + 4
    let rprob (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if b i then p i else 1 - p i
    let fH (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if g i (b (i + 4)) (b i) then 1 else 0
    let fT (i : Fin 5) (b : Fin 5 → Bool) : ℝ := if g i (b (i + 4)) (b i) then 0 else 1
    have hf_sub (f : Fin 5 → (Fin 5 → Bool) → ℝ)
        (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) (b : Fin 5 → Bool) :
        ∏ i : Fin 5, f i b ≤ f k b * f k1 b * f k2 b := by
      have hne01 : k ≠ k1 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k1]; rw [if_neg hne]; fin_cases k <;> decide
        · dsimp only [k1]; rw [if_pos hck]; fin_cases k <;> decide
      have hne02 : k ≠ k2 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k2]; rw [if_neg hne]; fin_cases k <;> decide
        · dsimp only [k2]; rw [if_pos hck]; fin_cases k <;> decide
      have hne12 : k1 ≠ k2 := by
        rcases hc with hc4 | hck
        · have hne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
          dsimp only [k1, k2]; rw [if_neg hne, if_neg hne]; fin_cases k <;> decide
        · dsimp only [k1, k2]; rw [if_pos hck, if_pos hck]; fin_cases k <;> decide
      have hsub : ({k, k1, k2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub]
      have h1 : ∏ i ∈ Finset.univ \ {k, k1, k2}, f i b ≤ 1 :=
        Finset.prod_le_one (fun i _ => hf0 i b) (fun i _ => hf1 i b)
      have h2 : 0 ≤ ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b :=
        Finset.prod_nonneg fun i _ => hf0 i b
      calc
        (∏ i ∈ Finset.univ \ {k, k1, k2}, f i b) * ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b
          ≤ 1 * ∏ i ∈ ({k, k1, k2} : Finset (Fin 5)), f i b := mul_le_mul_of_nonneg_right h1 h2
        _ = f k b * f k1 b * f k2 b := by
          rw [one_mul, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12, mul_assoc]
    let d_k : Fin 5 := if c = k then k + 4 else k
    let d_1a : Fin 5 := k1 + 4
    let d_1b : Fin 5 := k1
    let d_2a : Fin 5 := k2 + 4
    let d_2b : Fin 5 := k2
    let m0 (bl : Bool) : ℝ := ∑ x : Bool, (if x then p d_k else 1 - p d_k) *
      (if bl then (if g k x x then (1 : ℝ) else 0) else (if g k x x then 0 else 1))
    let m1 (bl : Bool) : ℝ := ∑ x : Bool, ∑ y : Bool,
      (if x then p d_1a else 1 - p d_1a) * (if y then p d_1b else 1 - p d_1b) *
      (if bl then (if g k1 x y then (1 : ℝ) else 0) else (if g k1 x y then 0 else 1))
    let m2 (bl : Bool) : ℝ := ∑ x : Bool, ∑ y : Bool,
      (if x then p d_2a else 1 - p d_2a) * (if y then p d_2b else 1 - p d_2b) *
      (if bl then (if g k2 x y then (1 : ℝ) else 0) else (if g k2 x y then 0 else 1))
    have hbound_col (bl : Bool) (f : Fin 5 → (Fin 5 → Bool) → ℝ)
        (hf_eq : ∀ i b, f i b = if bl then (if g i (b (i + 4)) (b i) then 1 else 0)
          else (if g i (b (i + 4)) (b i) then 0 else 1))
        (hf0 : ∀ i b, 0 ≤ f i b) (hf1 : ∀ i b, f i b ≤ 1) :
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * ∏ i : Fin 5, f i b ≤
          m0 bl * m1 bl * m2 bl := by
      have hle : ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * ∏ i : Fin 5, f i b ≤
          ∑ b : Fin 5 → Bool, (∏ i : Fin 5, rprob i b) * (f k b * f k1 b * f k2 b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hf_sub f hf0 hf1 b)
          (Finset.prod_nonneg fun i _ => by
            dsimp [rprob]; cases b i
            · exact sub_nonneg.mpr (hp i).2
            · exact (hp i).1)
      refine hle.trans_eq ?_
      have hgk_eq (b : Fin 5 → Bool) : g k (b (k + 4)) (b k) = g k (b d_k) (b d_k) := by
        apply hign
        by_cases hck : c = k
        · simp [hck, d_k, show ¬ (k = k + 4) by fin_cases k <;> decide]
        · have hc4 : c = k + 4 := hc.resolve_right hck
          simp [hc4, d_k, show ¬ (k = k + 4) by fin_cases k <;> decide]
      let e : Fin 5 → Fin 5 := ![d_k, d_1a, d_1b, d_2a, d_2b]
      have he_inj : Function.Injective e := by
        have hpair : ∀ x y : Fin 5, e x = e y → x = y := by
          rcases hc with hc4 | hck
          · have hck_ne : c ≠ k := by rw [hc4]; fin_cases k <;> decide
            dsimp only [e, d_k, d_1a, d_1b, d_2a, d_2b, k1, k2]
            rw [if_neg hck_ne, if_neg hck_ne, if_neg hck_ne]
            fin_cases k <;> intro x y hxy <;> fin_cases x <;> fin_cases y
            all_goals first | rfl | (exfalso; exact (by decide : _ ≠ _) hxy)
          · dsimp only [e, d_k, d_1a, d_1b, d_2a, d_2b, k1, k2]
            rw [if_pos hck, if_pos hck, if_pos hck]
            fin_cases k <;> intro x y hxy <;> fin_cases x <;> fin_cases y
            all_goals first | rfl | (exfalso; exact (by decide : _ ≠ _) hxy)
        exact hpair
      let perm : Fin 5 ≃ Fin 5 := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
      let eqv : (Fin 5 → Bool) ≃ (Fin 5 → Bool) := Equiv.piCongrLeft' (fun _ => Bool) perm
      rw [← Equiv.sum_comp eqv]
      have hv (b : Fin 5 → Bool) (j : Fin 5) : eqv b (e j) = b j := by
        change b (perm.symm (perm j)) = b j
        rw [Equiv.symm_apply_apply]
      have hrew (b : Fin 5 → Bool) :
          (∏ i : Fin 5, rprob i (eqv b)) * (f k (eqv b) * f k1 (eqv b) * f k2 (eqv b)) =
          ((if b 0 then p d_k else 1 - p d_k) *
            (if bl then (if g k (b 0) (b 0) then (1 : ℝ) else 0) else (if g k (b 0) (b 0) then 0 else 1))) *
          (((if b 1 then p d_1a else 1 - p d_1a) * (if b 2 then p d_1b else 1 - p d_1b)) *
            (if bl then (if g k1 (b 1) (b 2) then (1 : ℝ) else 0) else (if g k1 (b 1) (b 2) then 0 else 1))) *
          (((if b 3 then p d_2a else 1 - p d_2a) * (if b 4 then p d_2b else 1 - p d_2b)) *
            (if bl then (if g k2 (b 3) (b 4) then (1 : ℝ) else 0) else (if g k2 (b 3) (b 4) then 0 else 1))) := by
        have hpr : ∏ i : Fin 5, rprob i (eqv b) = ∏ j : Fin 5, rprob (e j) (eqv b) :=
          (Equiv.prod_comp perm (fun i => rprob i (eqv b))).symm
        rw [hpr, Fin.prod_univ_five, hf_eq k, hf_eq k1, hf_eq k2, hgk_eq]
        dsimp only [rprob]
        have h0' : eqv b d_k = b 0 := hv b 0
        have h1' : eqv b d_1a = b 1 := hv b 1
        have h2' : eqv b d_1b = b 2 := hv b 2
        have h3' : eqv b d_2a = b 3 := hv b 3
        have h4' : eqv b d_2b = b 4 := hv b 4
        have h1a : eqv b (k1 + 4) = b 1 := h1'
        have h1b : eqv b k1 = b 2 := h2'
        have h2a : eqv b (k2 + 4) = b 3 := h3'
        have h2b : eqv b k2 = b 4 := h4'
        change ((if eqv b d_k then p d_k else 1 - p d_k) *
          (if eqv b d_1a then p d_1a else 1 - p d_1a) *
          (if eqv b d_1b then p d_1b else 1 - p d_1b) *
          (if eqv b d_2a then p d_2a else 1 - p d_2a) *
          (if eqv b d_2b then p d_2b else 1 - p d_2b)) *
          ((if bl then (if g k (eqv b d_k) (eqv b d_k) then (1 : ℝ) else 0)
            else (if g k (eqv b d_k) (eqv b d_k) then 0 else 1)) *
          (if bl then (if g k1 (eqv b (k1 + 4)) (eqv b k1) then (1 : ℝ) else 0)
            else (if g k1 (eqv b (k1 + 4)) (eqv b k1) then 0 else 1)) *
          (if bl then (if g k2 (eqv b (k2 + 4)) (eqv b k2) then (1 : ℝ) else 0)
            else (if g k2 (eqv b (k2 + 4)) (eqv b k2) then 0 else 1))) = _
        rw [h0', h1', h2', h3', h4']
        ring
      simp_rw [hrew]
      rw [sum_bool5]
      have hfactor (a0 : Bool → ℝ) (a1 : Bool → Bool → ℝ) (a2 : Bool → Bool → ℝ) :
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            a0 b0 * a1 b1 b2 * a2 b3 b4) =
          (∑ b0 : Bool, a0 b0) * (∑ b1 : Bool, ∑ b2 : Bool, a1 b1 b2) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4) := by
        symm
        calc ((∑ b0 : Bool, a0 b0) * (∑ b1 : Bool, ∑ b2 : Bool, a1 b1 b2)) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4)
            = (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, a0 b0 * a1 b1 b2) * (∑ b3 : Bool, ∑ b4 : Bool, a2 b3 b4) := by
                congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b0 _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => ?_
                rw [Finset.mul_sum]
          _ = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
                a0 b0 * a1 b1 b2 * a2 b3 b4 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b0 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b1 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b2 _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b3 _ => ?_
                rw [Finset.mul_sum]
      exact hfactor
        (fun x => (if x then p d_k else 1 - p d_k) *
          (if bl then (if g k x x then (1 : ℝ) else 0) else (if g k x x then 0 else 1)))
        (fun x y => ((if x then p d_1a else 1 - p d_1a) * (if y then p d_1b else 1 - p d_1b)) *
          (if bl then (if g k1 x y then (1 : ℝ) else 0) else (if g k1 x y then 0 else 1)))
        (fun x y => ((if x then p d_2a else 1 - p d_2a) * (if y then p d_2b else 1 - p d_2b)) *
          (if bl then (if g k2 x y then (1 : ℝ) else 0) else (if g k2 x y then 0 else 1)))
    have hm0_sum : m0 true + m0 false = 1 := by
      dsimp only [m0]; rw [Fintype.sum_bool, Fintype.sum_bool]
      cases g k true true <;> cases g k false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hm1_sum : m1 true + m1 false = 1 := by
      dsimp only [m1]; simp_rw [Fintype.sum_bool]
      cases g k1 true true <;> cases g k1 true false <;> cases g k1 false true <;> cases g k1 false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hm2_sum : m2 true + m2 false = 1 := by
      dsimp only [m2]; simp_rw [Fintype.sum_bool]
      cases g k2 true true <;> cases g k2 true false <;> cases g k2 false true <;> cases g k2 false false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hprob_nn (i : Fin 5) (x : Bool) : 0 ≤ (if x then p i else 1 - p i) := by
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact sub_nonneg.mpr (hp i).2
      · simp only [↓reduceIte]; exact (hp i).1
    have hm_nn (bl : Bool) : 0 ≤ m0 bl ∧ 0 ≤ m1 bl ∧ 0 ≤ m2 bl := by
      refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hprob_nn d_k x) (by split_ifs <;> norm_num),
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hprob_nn d_1a x) (hprob_nn d_1b y)) (by split_ifs <;> norm_num),
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hprob_nn d_2a x) (hprob_nn d_2b y)) (by split_ifs <;> norm_num)⟩
    have hHbd := hbound_col true fH (fun i b => rfl) (fun i b => by dsimp [fH]; split <;> norm_num) (fun i b => by dsimp [fH]; split <;> norm_num)
    have hTbd := hbound_col false fT (fun i b => rfl) (fun i b => by dsimp [fT]; split <;> norm_num) (fun i b => by dsimp [fT]; split <;> norm_num)
    rw [hH_eq, hT_eq]
    have hmul := mul_le_mul hHbd hTbd
      (Finset.sum_nonneg fun b _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => hprob_nn i (b i))
        (Finset.prod_nonneg fun i _ => by dsimp only [fT]; split_ifs <;> norm_num))
      (mul_nonneg (mul_nonneg (hm_nn true).1 (hm_nn true).2.1) (hm_nn true).2.2)
    have hprod_le : (m0 true * m1 true * m2 true) * (m0 false * m1 false * m2 false) ≤ 1 / 64 := by
      have amgm {x y : ℝ} (hs : x + y = 1) : x * y ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (x - y), hs]
      have p0 : m0 true * m0 false ≤ 1 / 4 := amgm hm0_sum
      have p1 : m1 true * m1 false ≤ 1 / 4 := amgm hm1_sum
      have p2 : m2 true * m2 false ≤ 1 / 4 := amgm hm2_sum
      have hreg : (m0 true * m1 true * m2 true) * (m0 false * m1 false * m2 false) =
          (m0 true * m0 false) * (m1 true * m1 false) * (m2 true * m2 false) := by ring
      rw [hreg]
      have a1 := mul_le_mul p0 p1 (mul_nonneg (hm_nn true).2.1 (hm_nn false).2.1) (by norm_num)
      have a2 := mul_le_mul a1 p2 (mul_nonneg (hm_nn true).2.2 (hm_nn false).2.2) (by norm_num)
      linarith only [a2]
    exact (hmul.trans hprod_le).trans (by norm_num)
  by_cases hconst : ∃ k : Fin 5, (∀ a b, g k a b = false) ∨ (∀ a b, g k a b = true)
  · obtain ⟨k, hkf | hkt⟩ := hconst
    · have hHz : headPoly q t = 0 := by
        rw [hH_eq]; apply Finset.sum_eq_zero; intro b _
        rw [show (∏ i : Fin 5, if g i (b (i + 4)) (b i) = true then (1 : ℝ) else 0) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkf]), mul_zero]
      rw [hHz, zero_mul]; norm_num
    · have hTz : tailPoly q t = 0 := by
        rw [hT_eq]; apply Finset.sum_eq_zero; intro b _
        rw [show (∏ i : Fin 5, if g i (b (i + 4)) (b i) = true then (0 : ℝ) else 1) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkt]), mul_zero]
      rw [hTz, mul_zero]; norm_num
  by_cases hdep : ∃ k : Fin 5, (∀ a b, g k a b = a) ∨ (∀ a b, g k a b = b)
  · obtain ⟨k, hka | hkb⟩ := hdep
    · exact hdrop_bound k k (.inr rfl) (fun a a' b b' h => by
        have hne : k ≠ k + 4 := by fin_cases k <;> decide
        rw [if_neg hne] at h; rw [hka, hka, h])
    · exact hdrop_bound k (k + 4) (.inl rfl) (fun a a' b b' h => by
        rw [if_pos rfl] at h; rw [hkb, hkb, h])
  push Not at hconst hdep
  have hAO (i : Fin 5) : ∃ oi : Bool, ∀ a b, g i a b = gate oi a b := by
    rcases mono_bool2_cases' (g i) (hmono i) with h | h | h | h | h | h
    · obtain ⟨a, b, hab⟩ := (hconst i).1; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hconst i).2; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hdep i).1; exact (hab (h a b)).elim
    · obtain ⟨a, b, hab⟩ := (hdep i).2; exact (hab (h a b)).elim
    · exact ⟨false, fun a b => by simp [gate, h]⟩
    · exact ⟨true, fun a b => by simp [gate, h]⟩
  choose o ho using hAO
  have hHeq : headPoly q t = h5Gate p o := by
    rw [hH_eq]; unfold h5Gate
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; rw [ho i]
  have hTeq : tailPoly q t = t5Gate p o := by
    rw [hT_eq]; unfold t5Gate
    apply Finset.sum_congr rfl; intro b _; congr 1
    apply Finset.prod_congr rfl; intro i _; rw [ho i]
  rw [hHeq, hTeq]
  exact gate_canonical_bound p hp o

/-! ## 3. General-n reduction from any induced `C_5` to `c5_bin_mul_le` -/

theorem c5_col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hc5 : IsC5 p S) :
    col p t S true * col p t S false ≤ 17 / 1000 := by
  classical
  obtain ⟨e, he_inj, hSeq, hadj⟩ := hc5
  let mapD : Die 5 → Die n := fun d =>
    ⟨d.val.image e, by rw [Finset.card_image_of_injective _ he_inj, d.property]⟩
  have mapD_inj : Function.Injective mapD := fun d d' h =>
    Subtype.ext (Finset.image_injective he_inj (congrArg Subtype.val h))
  let cycN (i : Fin 5) : Die n := mapD (cEdge5 i)
  have cycN_inj : Function.Injective cycN := mapD_inj.comp cEdge5_inj
  have cycN_live (i : Fin 5) : cycN i ∈ live p := by
    have h1 : Adj p (e i) (e (i + 1)) := (hadj i (i + 1)).mpr (.inl rfl)
    obtain ⟨d, hd, hi1, hi2, _⟩ := h1
    have hdeq : d = cycN i := Subtype.ext (by
      rw [die_pair_eq hi1 hi2 (fun h => by
        have hi_eq := he_inj h
        revert hi_eq; fin_cases i <;> decide)]
      simp [cycN, mapD, cEdge5])
    rwa [← hdeq]
  have live_in_S_eq (d : Die n) (hd : d ∈ live p) (i : Fin 5) (hi : e i ∈ d.val) :
      d = cycN (i + 4) ∨ d = cycN i ∨ (∀ j : Fin 5, e j ∈ d.val → j = i) := by
    by_cases hother : ∃ j : Fin 5, j ≠ i ∧ e j ∈ d.val
    · obtain ⟨j, hji, hj⟩ := hother
      have hne : e i ≠ e j := fun h => hji (he_inj h.symm)
      have ha : Adj p (e i) (e j) := ⟨d, hd, hi, hj, hne⟩
      rcases (hadj i j).mp ha with hj_eq | hi_eq
      · right; left
        have hd_eq : d = cycN i := Subtype.ext (by
          rw [die_pair_eq hi hj hne, hj_eq]; simp [cycN, mapD, cEdge5])
        exact hd_eq
      · left
        have hj_eq : j = i + 4 := by revert hi_eq; fin_cases i <;> fin_cases j <;> decide
        have hcyc_eq : (cycN j).val = {e j, e (j + 1)} := by simp [cycN, mapD, cEdge5]
        have hd_eq : d = cycN j := Subtype.ext (by rw [die_pair_eq hj hi hne.symm, hcyc_eq, ← hi_eq])
        exact hd_eq.trans (congrArg cycN hj_eq)
    · push Not at hother
      exact .inr (.inr fun j hj => by_contra fun hne => hother j hne hj)
  let patch5 (z : Outcome 5) (w : Outcome n) : Outcome n := fun d =>
    if d = cycN 0 then z (cEdge5 0)
    else if d = cycN 1 then z (cEdge5 1)
    else if d = cycN 2 then z (cEdge5 2)
    else if d = cycN 3 then z (cEdge5 3)
    else if d = cycN 4 then z (cEdge5 4)
    else w d
  let p5 : Die 5 → I := fun d => p (mapD d)
  let F : Local 5 := fun i z => avg p (fun w => (t (e i) (fun d => patch5 z w d.val) : ℝ))
  have hF_valid : Valid F := by
    refine ⟨?_, ?_⟩
    · intro i z
      exact ⟨avg_nonneg (fun _ => (t (e i) _).property.1) p,
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (e i) _).property.2 (mass_good p w)).trans_eq
          (by simpa [avg] using avg_one p)⟩
    · intro i z u hzu
      unfold F avg
      apply Finset.sum_congr rfl; intro w _
      congr 1; apply congrArg (fun x : I => (x : ℝ)); apply congrArg (t (e i))
      funext d
      dsimp only [patch5]
      split_ifs with h0 h1 h2 h3 h4
      · congr 1; exact hzu (cEdge5 0) (by
          have : e i ∈ (cycN 0).val := h0 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 1) (by
          have : e i ∈ (cycN 1).val := h1 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 2) (by
          have : e i ∈ (cycN 2).val := h2 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 3) (by
          have : e i ∈ (cycN 3).val := h3 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · congr 1; exact hzu (cEdge5 4) (by
          have : e i ∈ (cycN 4).val := h4 ▸ d.property
          simpa [cycN, mapD, he_inj.eq_iff] using this)
      · rfl
  have hF_on : ∀ i z y, (∀ d ∈ c5Edges, z d = y d) → F i z = F i y := by
    intro i z y hzy
    unfold F avg
    apply Finset.sum_congr rfl; intro w _
    congr 1; apply congrArg (fun x : I => (x : ℝ)); apply congrArg (t (e i))
    funext d
    dsimp only [patch5]
    split_ifs <;> try rfl
    all_goals exact hzy _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hc5_cov : BinaryReduction.Sparse.Covers c5Edges := fun i =>
    ⟨cEdge5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [cEdge5]⟩
  obtain ⟨q5, t5, ht5, hq5_live, hH5, hT5⟩ :=
    BinaryReduction.Sparse.binary p5 hF_valid hc5_cov (fun i z y hzy _ => hF_on i z y hzy)
  -- Show col p t S bl = allProb p5 (face bl F) via pinning the 5 cycle dice and independence!
  have pin_ign {g : Outcome n → ℝ} {d : Die n}
      (hg : ∀ x y, (∀ q ≠ d, x q = y q) → g x = g y) (q : Die n → I) (s : Bool) :
      avg (pin q d s) g = avg q g := by
    unfold avg
    rw [← finite_integral _ g, ← finite_integral _ g]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun u => hg _ _ fun x hx => ?_
    simp only [bits, pin, Function.update_of_ne hx]
  have patch5_indep (z : Outcome 5) (bl : Bool) :
      avg p (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 z w d.val))) =
      ∏ i : Fin 5, avg p (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) := by
    have hread (i : Fin 5) (w u : Outcome n)
        (hwu : ∀ d : Die n, e i ∈ d.val → (∀ j : Fin 5, d ≠ cycN j) → w d = u d) :
        face bl (t (e i) (fun d => patch5 z w d.val)) =
        face bl (t (e i) (fun d => patch5 z u d.val)) := by
      congr 1; congr 1; funext d
      dsimp only [patch5]
      by_cases h0 : d.val = cycN 0; · simp [h0]
      by_cases h1 : d.val = cycN 1; · simp [h1]
      by_cases h2 : d.val = cycN 2; · simp [h2]
      by_cases h3 : d.val = cycN 3; · simp [h3]
      by_cases h4 : d.val = cycN 4; · simp [h4]
      simp [h0, h1, h2, h3, h4, hwu d.val d.property (fun j => by fin_cases j <;> assumption)]
    have hrec : ∀ (m : ℕ) (q : Die n → I), (live q).card = m → live q ⊆ live p →
        avg q (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 z w d.val))) =
        ∏ i : Fin 5, avg q (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro q hqm hqp
        by_cases hl : live q = ∅
        · obtain ⟨w, hw⟩ := pure_law hl; simp only [hw]
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        have hpin_sub (s : Bool) : live (pin q d s) ⊆ live p := fun x hx =>
          hqp (by
            by_cases hxd : x = d
            · subst x; cases s <;> simp [pin, mem_live] at hx
            · simpa [pin, mem_live, Function.update_of_ne hxd] using hx)
        have hIH (s : Bool) := ih (live (pin q d s)).card (hqm ▸ pin_live hd s) (pin q d s) rfl (hpin_sub s)
        rw [avg_split q d, hIH false, hIH true]
        by_cases hcyc : ∃ j : Fin 5, d = cycN j
        · obtain ⟨j, rfl⟩ := hcyc
          have hign (i : Fin 5) (s : Bool) :
              avg (pin q (cycN j) s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
              avg q (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) :=
            pin_ign (fun x y hxy => hread i x y fun x' _ hno => hxy x' (hno j)) q s
          simp only [hign]; ring
        · push Not at hcyc
          by_cases hhit : ∃ i : Fin 5, e i ∈ d.val
          · obtain ⟨i₀, hi₀⟩ := hhit
            have honly : ∀ j : Fin 5, e j ∈ d.val → j = i₀ := by
              rcases live_in_S_eq d (hqp hd) i₀ hi₀ with h | h | h
              · exact (hcyc (i₀ + 4) h).elim
              · exact (hcyc i₀ h).elim
              · exact h
            have hother (j : Fin 5) (hj : j ≠ i₀) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) =
                avg q (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) :=
              pin_ign (fun x y hxy => hread j x y fun x' hx' _ =>
                hxy x' fun heq => hj (honly j (by rw [← heq]; exact hx'))) q s
            have hprod (s : Bool) :
                ∏ i : Fin 5, avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
                avg (pin q d s) (fun w => face bl (t (e i₀) (fun x => patch5 z w x.val))) *
                ∏ j ∈ Finset.univ.erase i₀, avg q (fun w => face bl (t (e j) (fun x => patch5 z w x.val))) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1
              exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1 s
            rw [hprod false, hprod true,
              ← Finset.mul_prod_erase Finset.univ (fun i => avg q _) (Finset.mem_univ i₀),
              avg_split q d (fun w => face bl (t (e i₀) (fun x => patch5 z w x.val)))]
            ring
          · push Not at hhit
            have hign (i : Fin 5) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) =
                avg q (fun w => face bl (t (e i) (fun x => patch5 z w x.val))) :=
              pin_ign (fun x y hxy => hread i x y fun x' hx' _ =>
                hxy x' fun heq => hhit i (by rw [← heq]; exact hx')) q s
            simp only [hign]; ring
    exact hrec (live p).card p rfl Finset.Subset.rfl
  have hcol_eq (bl : Bool) :
      col p t S bl = avg p5 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) := by
    have hface_avg (i : Fin 5) (z : Outcome 5) :
        avg p (fun w => face bl (t (e i) (fun d => patch5 z w d.val))) =
        face bl (⟨F i z, hF_valid.bound i z⟩ : I) := by
      cases bl
      · simp only [face, Bool.false_eq_true, ↓reduceIte, F, avg]
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [show ∑ w, mass p w = 1 by simpa [avg] using avg_one p]
      · simp only [face, ↓reduceIte, F]
    let pin5 (b : Fin 5 → Bool) : Die n → I :=
      pin (pin (pin (pin (pin p (cycN 0) (b 0)) (cycN 1) (b 1)) (cycN 2) (b 2)) (cycN 3) (b 3)) (cycN 4) (b 4)
    have hval_b (b : Fin 5 → Bool) :
        avg (pin5 b) (unanimous t S bl) =
        avg p (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 (out5 b) w d.val))) := by
      have h1 : avg (pin5 b) (unanimous t S bl) =
          avg (pin5 b) (fun w => ∏ i : Fin 5, face bl (t (e i) (fun d => patch5 (out5 b) w d.val))) := by
        unfold avg; apply Finset.sum_congr rfl; intro w _
        rcases (mass_good _ w).eq_or_lt with hz | hz
        · rw [← hz, zero_mul, zero_mul]
        have hwb (j : Fin 5) : w (cycN j) = b j := by
          have hh := support.mp hz (cycN j)
          have hne (u v : Fin 5) (huv : u ≠ v) : cycN u ≠ cycN v := fun h => huv (cycN_inj h)
          have hpin_at (k : Fin 5) : pin5 b (cycN k) = if b k then 1 else 0 := by
            have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by fin_cases k <;> simp
            rcases hk with rfl | rfl | rfl | rfl | rfl
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 0 4 (by decide)),
                Function.update_of_ne (hne 0 3 (by decide)),
                Function.update_of_ne (hne 0 2 (by decide)),
                Function.update_of_ne (hne 0 1 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 1 4 (by decide)),
                Function.update_of_ne (hne 1 3 (by decide)),
                Function.update_of_ne (hne 1 2 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 2 4 (by decide)),
                Function.update_of_ne (hne 2 3 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_of_ne (hne 3 4 (by decide)), Function.update_self]
            · dsimp only [pin5, pin]
              rw [Function.update_self]
          rw [hpin_at j] at hh
          cases hb : b j <;> cases hw : w (cycN j)
          · rfl
          · exfalso; rw [hb, hw] at hh; simp only [prob, Bool.false_eq_true, ↓reduceIte,
              Set.Icc.coe_zero, lt_self_iff_false] at hh
          · exfalso; rw [hb, hw] at hh; simp only [prob, Bool.false_eq_true, ↓reduceIte,
              Set.Icc.coe_one, sub_self, lt_self_iff_false] at hh
          · rfl
        have hpw : patch5 (out5 b) w = w := by
          funext d
          have hne (u v : Fin 5) (huv : u ≠ v) : cEdge5 u ≠ cEdge5 v := fun h => huv (cEdge5_inj h)
          by_cases h0 : d = cycN 0
          · subst d; dsimp only [patch5, out5]
            rw [if_pos rfl, if_pos rfl, hwb 0]
          by_cases h1 : d = cycN 1
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_pos rfl, if_neg (hne 1 0 (by decide)), if_pos rfl, hwb 1]
          by_cases h2 : d = cycN 2
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_pos rfl,
              if_neg (hne 2 0 (by decide)), if_neg (hne 2 1 (by decide)), if_pos rfl, hwb 2]
          by_cases h3 : d = cycN 3
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl,
              if_neg (hne 3 0 (by decide)), if_neg (hne 3 1 (by decide)),
              if_neg (hne 3 2 (by decide)), if_pos rfl, hwb 3]
          by_cases h4 : d = cycN 4
          · subst d; dsimp only [patch5, out5]
            rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos rfl,
              if_neg (hne 4 0 (by decide)), if_neg (hne 4 1 (by decide)),
              if_neg (hne 4 2 (by decide)), if_neg (hne 4 3 (by decide)), if_pos rfl, hwb 4]
          dsimp only [patch5]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        congr 1; dsimp only; rw [hpw, unanimous, hSeq, Finset.prod_image (fun i _ j _ h => he_inj h)]
      rw [h1]
      have hign_c (j : Fin 5) (q : Die n → I) (s : Bool) :
          avg (pin q (cycN j) s) (fun w => ∏ i : Fin 5, face bl (t (e i) (fun x => patch5 (out5 b) w x.val))) =
          avg q (fun w => ∏ i : Fin 5, face bl (t (e i) (fun x => patch5 (out5 b) w x.val))) := by
        apply pin_ign; intro x y hxy
        apply Finset.prod_congr rfl; intro i _
        congr 1; congr 1; funext x'
        dsimp only [patch5]
        by_cases h0 : x'.val = cycN 0; · simp [h0]
        by_cases h1 : x'.val = cycN 1; · simp [h1]
        by_cases h2 : x'.val = cycN 2; · simp [h2]
        by_cases h3 : x'.val = cycN 3; · simp [h3]
        by_cases h4 : x'.val = cycN 4; · simp [h4]
        simp [h0, h1, h2, h3, h4, hxy x'.val (by fin_cases j <;> assumption)]
      dsimp only [pin5]
      rw [hign_c 4, hign_c 3, hign_c 2, hign_c 1, hign_c 0]
    have hsplit_sum (q : Die n → I) (d : Die n) (f : Outcome n → ℝ) :
        avg q f = ∑ b : Bool, prob (q d) b * avg (pin q d b) f := by
      rw [avg_split q d f, Fintype.sum_bool, prob, prob]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hlhs : col p t S bl =
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, prob (p (cycN i)) (b i)) *
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
      have hval_eval (b : Fin 5 → Bool) :
          avg (pin5 b) (unanimous t S bl) =
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
        rw [hval_b, patch5_indep]
        exact Finset.prod_congr rfl fun i _ => hface_avg i _
      have hstep (q : Die n → I) (d : Die n) (f : Outcome n → ℝ) := hsplit_sum q d f
      have hq4 (b0 b1 b2 b3 : Bool) :
          avg (pin (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (cycN 3) b3) (unanimous t S bl) =
          ∑ b4 : Bool, prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 4)]
        apply Finset.sum_congr rfl; intro b4 _
        have hupd : pin (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (cycN 3) b3 (cycN 4) =
            p (cycN 4) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd]
        congr 1
        exact hval_eval ![b0, b1, b2, b3, b4]
      have hq3 (b0 b1 b2 : Bool) :
          avg (pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2) (unanimous t S bl) =
          ∑ b3 : Bool, ∑ b4 : Bool, prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 3)]
        apply Finset.sum_congr rfl; intro b3 _
        have hupd : pin (pin (pin p (cycN 0) b0) (cycN 1) b1) (cycN 2) b2 (cycN 3) = p (cycN 3) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq4, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      have hq2 (b0 b1 : Bool) :
          avg (pin (pin p (cycN 0) b0) (cycN 1) b1) (unanimous t S bl) =
          ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            prob (p (cycN 2)) b2 * prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 2)]
        apply Finset.sum_congr rfl; intro b2 _
        have hupd : pin (pin p (cycN 0) b0) (cycN 1) b1 (cycN 2) = p (cycN 2) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq3, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      have hq1 (b0 : Bool) :
          avg (pin p (cycN 0) b0) (unanimous t S bl) =
          ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
            prob (p (cycN 1)) b1 * prob (p (cycN 2)) b2 * prob (p (cycN 3)) b3 * prob (p (cycN 4)) b4 *
            ∏ i : Fin 5, face bl (⟨F i (out5 ![b0, b1, b2, b3, b4]), hF_valid.bound i _⟩ : I) := by
        rw [hstep _ (cycN 1)]
        apply Finset.sum_congr rfl; intro b1 _
        have hupd : pin p (cycN 0) b0 (cycN 1) = p (cycN 1) := by
          simp [pin, cycN_inj.eq_iff]
        rw [hupd, hq2, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b2 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b4 _; ring
      unfold col
      rw [hstep p (cycN 0), sum_bool5]
      apply Finset.sum_congr rfl; intro b0 _
      rw [hq1, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b1 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b2 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b3 _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b4 _
      rw [Fin.prod_univ_five, Fin.prod_univ_five]
      have hv0 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 0 = b0 := rfl
      have hv1 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 1 = b1 := rfl
      have hv2 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 2 = b2 := rfl
      have hv3 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 3 = b3 := rfl
      have hv4 : (![b0, b1, b2, b3, b4] : Fin 5 → Bool) 4 = b4 := rfl
      rw [hv0, hv1, hv2, hv3, hv4]
      ring
    have hrhs : avg p5 (fun z => ∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) =
        ∑ b : Fin 5 → Bool, (∏ i : Fin 5, prob (p (cycN i)) (b i)) *
          ∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I) := by
      unfold avg
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Outcome 5 => fun i => z (cEdge5 i))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro b _
      have heq_f : ∀ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
          mass p5 z * (∏ i : Fin 5, face bl (⟨F i z, hF_valid.bound i z⟩ : I)) =
          mass p5 z * (∏ i : Fin 5, face bl (⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ : I)) := by
        intro z hz
        congr 1; apply Finset.prod_congr rfl; intro i _
        have hF_eq : F i z = F i (out5 b) := hF_on i z (out5 b) fun d hd => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          have hcb := congrFun (Finset.mem_filter.mp hz).2 j
          have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
          rcases hj with rfl | rfl | rfl | rfl | rfl <;>
            simp [out5, cEdge5_inj.eq_iff] <;> exact hcb
        have hsub : (⟨F i z, hF_valid.bound i z⟩ : I) = ⟨F i (out5 b), hF_valid.bound i (out5 b)⟩ :=
          Subtype.ext hF_eq
        rw [hsub]
      rw [Finset.sum_congr rfl heq_f, ← Finset.sum_mul]
      congr 1
      have hsum_mass : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b), mass p5 z =
          ∏ i : Fin 5, prob (p (cycN i)) (b i) := by
        have hpart : ∀ z : Outcome 5, mass p5 z =
            (∏ d ∈ c5Edges, prob (p5 d) (z d)) * (∏ d ∈ Finset.univ \ c5Edges, prob (p5 d) (z d)) := fun z => by
          rw [mass_at, mul_comm, Finset.prod_sdiff (Finset.subset_univ c5Edges)]
        simp_rw [hpart]
        have hconst : ∀ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
            (∏ d ∈ c5Edges, prob (p5 d) (z d)) = ∏ i : Fin 5, prob (p (cycN i)) (b i) := by
          intro z hz
          rw [c5Edges, Finset.prod_image (fun i _ j _ h => cEdge5_inj h)]
          apply Finset.prod_congr rfl; intro i _
          have hcb := congrFun (Finset.mem_filter.mp hz).2 i
          rw [hcb]
        rw [Finset.sum_congr rfl fun z hz => by rw [hconst z hz], ← Finset.mul_sum]
        have hrest_one : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
            ∏ d ∈ Finset.univ \ c5Edges, prob (p5 d) (z d) = 1 := by
          let R := Finset.univ \ c5Edges
          let eR : (R → Bool) ≃ {z : Outcome 5 // (fun i => z (cEdge5 i)) = b} :=
            { toFun := fun r => ⟨fun d => if h : d ∈ R then r ⟨d, h⟩
                else if d = cEdge5 0 then b 0 else if d = cEdge5 1 then b 1
                else if d = cEdge5 2 then b 2 else if d = cEdge5 3 then b 3 else b 4,
                funext fun i => by
                  have hnot : cEdge5 i ∉ R := fun h =>
                    (Finset.mem_sdiff.mp h).2 (by rw [c5Edges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
                  dsimp only
                  rw [dif_neg hnot]
                  fin_cases i <;> simp [cEdge5_inj.eq_iff]⟩
              invFun := fun z r => z.1 r.1
              left_inv := fun r => funext fun ⟨d, hd⟩ => by simp [hd]
              right_inv := fun ⟨z, hz⟩ => Subtype.ext <| funext fun d => by
                by_cases hd : d ∈ R
                · simp [hd]
                · have hmem : d ∈ c5Edges := by
                    by_contra hnot; exact hd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hnot⟩)
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
                  have hcb := congrFun hz j
                  dsimp only
                  rw [dif_neg hd]
                  fin_cases j <;> simp [cEdge5_inj.eq_iff] <;> exact hcb.symm }
          have hsum_sub : ∑ z ∈ Finset.univ.filter (fun z : Outcome 5 => (fun i => z (cEdge5 i)) = b),
              ∏ d ∈ R, prob (p5 d) (z d) =
              ∑ z : {z : Outcome 5 // (fun i => z (cEdge5 i)) = b}, ∏ d ∈ R, prob (p5 d) (z.1 d) :=
            Finset.sum_subtype _ (fun z => by simp [Finset.mem_filter]) _
          rw [hsum_sub, ← Equiv.sum_comp eR]
          have heq_r (r : R → Bool) : (∏ d ∈ R, prob (p5 d) ((eR r).1 d)) = ∏ d : R, prob (p5 d.1) (r d) := by
            rw [← Finset.prod_coe_sort R]
            apply Finset.prod_congr rfl; intro ⟨d, hd⟩ _; simp [eR, hd]
          simp_rw [heq_r]
          rw [← Fintype.prod_sum]
          apply Finset.prod_eq_one; intro d _; simp [Fintype.sum_bool, prob]
        rw [hrest_one, mul_one]
      exact hsum_mass
    rw [hlhs, hrhs]
  have hH_le : col p t S true ≤ headPoly q5 t5 := by
    rw [hcol_eq true]
    exact hH5
  have hT_le : col p t S false ≤ tailPoly q5 t5 := by
    rw [hcol_eq false]
    have hl : avg p5 (fun z => ∏ i : Fin 5, face false (⟨F i z, hF_valid.bound i z⟩ : I)) =
        BinaryReduction.Rigidity.allProb p5 (fun i z => 1 - F i z) := by
      simp [avg, BinaryReduction.Rigidity.allProb, face]
    rw [hl]; exact hT5
  have hmul := mul_le_mul hH_le hT_le (col_nn _ _ _ _) ((col_nn _ _ _ _).trans hH_le)
  exact hmul.trans (c5_bin_mul_le q5 t5 ht5 hq5_live)

/-! ## 4. Main consequences for all odd n ≥ 5 and for 7 players -/

/-- Strengthened explicit rational lower bound `(2197/8000) * 2^(-m) ∈ groupPairsValues m`. -/
theorem sharp_const_mem (m : ℕ) :
    (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ m ∈ groupPairsValues m := by
  refine ⟨7 / 20, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Every `C_5` subset with `k` detached pairs (for any odd `n = 5 + 2k ≥ 5`) scores strictly below
`max groupPairsValues ((n - 3) / 2)`. -/
theorem c5_floorPay_lt {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (hc5 : IsC5 p S) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a < w := by
  have hlow : (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ w :=
    hw.2 (sharp_const_mem ((n - 3) / 2))
  have hm : (n - 3) / 2 = k + 1 := by omega
  have ha1 : (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * (a : ℝ) - 1)]
  have hak : (a : ℝ) ^ k * (1 - (a : ℝ)) ^ k ≤ (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)) ha1 k
  have hf0 : 0 ≤ floorPay p t S k a :=
    le_min (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr a.property.2) k) (col_nn _ _ _ _))
  have hsq : (floorPay p t S k a) ^ 2 ≤ (17 / 1000 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have h1 := min_le_left ((a : ℝ) ^ k * col p t S true) ((1 - (a : ℝ)) ^ k * col p t S false)
    have h2 := min_le_right ((a : ℝ) ^ k * col p t S true) ((1 - (a : ℝ)) ^ k * col p t S false)
    calc
      (floorPay p t S k a) ^ 2 = floorPay p t S k a * floorPay p t S k a := sq _
      _ ≤ ((a : ℝ) ^ k * col p t S true) * ((1 - (a : ℝ)) ^ k * col p t S false) :=
          mul_le_mul h1 h2 hf0 (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      _ = (col p t S true * col p t S false) * ((a : ℝ) ^ k * (1 - (a : ℝ)) ^ k) := by ring
      _ ≤ (17 / 1000 : ℝ) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul (c5_col_mul_le p t hc5) hak
            (mul_nonneg (pow_nonneg a.property.1 k) (pow_nonneg (sub_nonneg.mpr a.property.2) k))
            (by norm_num)
  have hlt_sq : (floorPay p t S k a) ^ 2 < ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by
    have hrhs : ((2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 =
        ((2197 / 8000 : ℝ) ^ 2 / 4) * (1 / 4 : ℝ) ^ k := by
      rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega, pow_add, pow_mul]
      norm_num; ring
    rw [hrhs]
    have hnum : (17 / 1000 : ℝ) < (2197 / 8000 : ℝ) ^ 2 / 4 := by norm_num
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    linarith only [hsq, mul_lt_mul_of_pos_right hnum hpos]
  have hlt : floorPay p t S k a < (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    by_contra! hge
    have h0 : 0 ≤ (2197 / 8000 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith only [hlt_sq, pow_le_pow_left₀ h0 hge 2]
  exact hlt.trans_le (hm ▸ hlow)

/-- Sharpened 5-player witness structure for ALL odd `n ≥ 5` (tightening `H1` of R3):
Hall-free, minimum live degree ≥ 2, and at least 6 live internal edges! -/
theorem five_liveIn_ge_six {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 6 ≤ (liveIn p S).card := by
  obtain ⟨hh, hdeg, h5⟩ := five_min_deg_ge_two ho hn p t hs hS a hw hgt
  refine ⟨hh, hdeg, ?_⟩
  by_contra! hlt
  have hc5 := five_eq_five_is_c5 p hS hdeg (by omega)
  exact (c5_floorPay_lt ho hn p t hs hS hc5 a hw).not_gt hgt

/-- Seven-player global edge-count breakthrough: every strict counterexample to
`value 7 = max groupPairsValues 2` is Hall-free and has at least 7 live edges! -/
theorem seven_counter_edges_ge_seven {p : Seven.Bias} {t : Seven.Tab} {w : ℝ}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 7 ≤ (live p).card := by
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hgt : wc < value 7 := (Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)
  have hmin : wc < min (headPoly p t) (tailPoly p t) := by
    rw [ht.balancedH, ht.balancedT, min_self]; exact hgt
  have hh := (odd_global_edges_ge (by decide) (by decide) p t hwc hmin).1
  refine ⟨hh, ?_⟩
  rcases seven_ge_seven_or_c5 hwc hmin with h7 | ⟨S, hS5, hc5, u, hu⟩
  · exact h7
  · exact False.elim ((c5_floorPay_lt (n := 7) (k := 1) (by decide) (by decide)
      p t (by omega) hS5 hc5 u hwc).not_gt hu)

/-- Tightened seven-player 5+2 window:
any 5+2 strategy reaching `value 7` forces `7 ≤ |live p| ≤ 11`, `6 ≤ |shared d u| ≤ 10`,
`|live p| ≤ |shared d u| + 1`, `HallFree u d.valᶜ`, and `min deg ≥ 2` inside `d.valᶜ`. -/
theorem seven_five_pair_window_six {p u : Seven.Bias} {t g : Seven.Tab} {w : ℝ} {d : Seven.Axis}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (hge : value 7 ≤ floorPay u g d.valᶜ 1 a) :
    7 ≤ (live p).card ∧ (live p).card ≤ 11 ∧
    6 ≤ (Seven.StrictPair.shared d u).card ∧ (Seven.StrictPair.shared d u).card ≤ 10 ∧
    (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 ∧
    HallFree u d.valᶜ ∧
    (∀ i ∈ d.valᶜ, 2 ≤ (adjSet u d.valᶜ i).card) := by
  obtain ⟨_, hp7⟩ := seven_counter_edges_ge_seven ht hnot
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hwc_lt : wc < floorPay u g d.valᶜ 1 a :=
    ((Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)).trans_le hge
  obtain ⟨hh, hdeg, hlive6⟩ := five_liveIn_ge_six (n := 7) (k := 1) (by decide) (by decide)
    u g (by rw [Seven.StrictPair.five d]) (Seven.StrictPair.five d) a hwc hwc_lt
  have hsh_eq : liveIn u d.valᶜ = Seven.StrictPair.shared d u := by
    ext e; simp [liveIn, Seven.StrictPair.shared, Seven.internal, and_comm]
  rw [hsh_eq] at hlive6
  have hsh_le : (Seven.StrictPair.shared d u).card ≤ 10 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Seven.StrictPair.ten d)
  have hsz : (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 := by
    by_contra! hlt
    exact (Seven.StrictPair.strict_size ht hlt g a).not_ge hge
  exact ⟨hp7, by omega, hlive6, hsh_le, hsz, hh, hdeg⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.CycleFive
