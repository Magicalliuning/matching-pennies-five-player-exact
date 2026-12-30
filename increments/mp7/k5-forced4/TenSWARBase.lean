import TenSparse9

/-! # Pure Analytic Foundation for `TenSWAR`

Contains the bit-free real-analytic inequalities underlying the 4 leaf types of `TenSWAR`:
1. Exact rational bracket `v_lo < w < v_hi` around the `groupPairsValues 2` maximum `w`.
2. `leafLin` (`u^2 H + (1 - u)^2 T ≤ v_lo ⇒ H T ≤ w (H + T)`).
3. `leafHT` (`H T + b H ≤ rhs` or `H T + b T ≤ rhs ⇒ H T ≤ w (H + T)`) for all 6 modes.
4. `k3_k2_face_nonneg`: exact Maclaurin + Cauchy-Schwarz proof that `H₄ T₄ ≤ w (H₄ + T₄)`
   on every 4D `K₃ + K₂` boundary face (both `(1, 4)` and `(4, 1)` orientations).
5. Exact 1D degree-2 Bernstein telescopic difference identities and affine interpolation in `v`. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARBase
open BinaryReduction BinaryReduction.Rigidity
noncomputable section

def vLoR : ℝ := 1166837 / (2 ^ 24 : ℝ)
def vHiR : ℝ := 1166839 / (2 ^ 24 : ℝ)

lemma vLoR_pos : 0 < vLoR := by unfold vLoR; norm_num
lemma vLoR_lt_Vlo : vLoR < Vlo := by unfold vLoR Vlo; norm_num
lemma Vhi_lt_vHiR : Vhi < vHiR := by unfold Vhi vHiR; norm_num

lemma vLoR_lt_w {w : ℝ} (hlo : Vlo < w) : vLoR < w := vLoR_lt_Vlo.trans hlo
lemma w_lt_vHiR {w : ℝ} (hhi : w < Vhi) : w < vHiR := hhi.trans Vhi_lt_vHiR

/-! ## 1. `leafLin` and `leafHT` (Shifted Hyperbola) Soundness -/

theorem lin_bound_sound {u v H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (h : u ^ 2 * H + (1 - u) ^ 2 * T ≤ v) : H * T ≤ v * (H + T) := by
  have hsq : 0 ≤ (u * H - (1 - u) * T) ^ 2 := sq_nonneg _
  have hid : (H + T) * (u ^ 2 * H + (1 - u) ^ 2 * T) - H * T = (u * H - (1 - u) * T) ^ 2 := by ring
  nlinarith

theorem shifted_hyperbola_core {k v b rhs H T : ℝ}
    (hv : 0 < v) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hb : v * (k ^ 2 - 1) ≤ b) (hrhs : rhs ≤ v ^ 2 * (k + 1) ^ 2)
    (h : H * T + b * H ≤ rhs) : H * T ≤ v * (H + T) := by
  by_cases hHv : H ≤ v
  · nlinarith
  · push Not at hHv
    have hHpos : 0 < H := hv.trans hHv
    have hcore : H * T + v * (k ^ 2 - 1) * H ≤ v ^ 2 * (k + 1) ^ 2 := by nlinarith
    have hid : H * (v * (H + T) - H * T) =
        v * (k * H - v * (k + 1)) ^ 2 + (H - v) * (v ^ 2 * (k + 1) ^ 2 - (H * T + v * (k ^ 2 - 1) * H)) := by
      ring
    have hnn : 0 ≤ H * (v * (H + T) - H * T) := by
      rw [hid]
      exact add_nonneg (mul_nonneg hv.le (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
    nlinarith

theorem shifted_hyperbola_swap {k v b rhs H T : ℝ}
    (hv : 0 < v) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hb : v * (k ^ 2 - 1) ≤ b) (hrhs : rhs ≤ v ^ 2 * (k + 1) ^ 2)
    (h : H * T + b * T ≤ rhs) : H * T ≤ v * (H + T) := by
  have h' := shifted_hyperbola_core hv hT hH hb hrhs (by linarith)
  linarith

def htModeBNum : Fin 6 → ℕ
  | 0 => 0
  | 1 => 12
  | 2 => 28
  | 3 => 56
  | 4 => 96
  | 5 => 144

def htModeRhs : Fin 6 → ℕ
  | 0 => 1298433
  | 1 => 1707972
  | 2 => 2201015
  | 3 => 2992001
  | 4 => 4040836
  | 5 => 5231733

private def htModeK : Fin 6 → ℝ
  | 0 => 1
  | 1 => 12938261 / 10000000
  | 2 => 16039433 / 10000000
  | 3 => 20359933 / 10000000
  | 4 => 25282186 / 10000000
  | 5 => 30146034 / 10000000

theorem htMode_sound (m : Fin 6) (swap : Bool) {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (h : H * T + ((htModeBNum m : ℝ) / 256) * (if swap then T else H) ≤
      (htModeRhs m : ℝ) / (2 ^ 26 : ℝ)) :
    H * T ≤ vLoR * (H + T) := by
  have hb : vLoR * (htModeK m ^ 2 - 1) ≤ (htModeBNum m : ℝ) / 256 := by
    fin_cases m <;> unfold vLoR htModeK htModeBNum <;> norm_num
  have hrhs : (htModeRhs m : ℝ) / (2 ^ 26 : ℝ) ≤ vLoR ^ 2 * (htModeK m + 1) ^ 2 := by
    fin_cases m <;> unfold vLoR htModeK htModeRhs <;> norm_num
  cases swap
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact shifted_hyperbola_core vLoR_pos hH hT hb hrhs h
  · simp only [↓reduceIte] at h
    exact shifted_hyperbola_swap vLoR_pos hH hT hb hrhs h

/-! ## 2. Exact `K₃ + K₂` Boundary-Face Nonnegativity for the Exact Irrational `w` -/

private lemma am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ^ ((1 : ℝ) / 3) ≤ x + y + z := by
  let a := x ^ ((1 : ℝ) / 3)
  let b := y ^ ((1 : ℝ) / 3)
  let c := z ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have hc : 0 ≤ c := Real.rpow_nonneg hz _
  have ha3 : a ^ 3 = x := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hb3 : b ^ 3 = y := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hc3 : c ^ 3 = z := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have habc : (x * y * z) ^ ((1 : ℝ) / 3) = a * b * c := by
    dsimp only [a, b, c]
    rw [Real.mul_rpow (mul_nonneg hx hy) hz, Real.mul_rpow hx hy]
  rw [habc, ← ha3, ← hb3, ← hc3]
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma cauchy_sqrt_unit {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.sqrt (a * q) + Real.sqrt ((1 - a) * (1 - q)) ≤ 1 := by
  have h1 : 0 ≤ Real.sqrt (a * q) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt ((1 - a) * (1 - q)) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (a * q) * Real.sqrt ((1 - a) * (1 - q)) =
      Real.sqrt ((a * (1 - q)) * ((1 - a) * q)) := by
    rw [← Real.sqrt_mul (mul_nonneg ha0 hq0)]
    congr 1; ring
  have ham : 2 * Real.sqrt ((a * (1 - q)) * ((1 - a) * q)) ≤ a * (1 - q) + (1 - a) * q := by
    have hsq : 0 ≤ (Real.sqrt (a * (1 - q)) - Real.sqrt ((1 - a) * q)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt ((a * (1 - q)) * ((1 - a) * q)) =
        Real.sqrt (a * (1 - q)) * Real.sqrt ((1 - a) * q) :=
      Real.sqrt_mul (mul_nonneg ha0 (by linarith)) _
    rw [hmul]
    nlinarith [Real.sq_sqrt (mul_nonneg ha0 (by linarith : 0 ≤ 1 - q)),
               Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 1 - a) hq0)]
  have hsq_sum : (Real.sqrt (a * q) + Real.sqrt ((1 - a) * (1 - q))) ^ 2 ≤ 1 := by
    have hsq1 : Real.sqrt (a * q) ^ 2 = a * q := Real.sq_sqrt (mul_nonneg ha0 hq0)
    have hsq2 : Real.sqrt ((1 - a) * (1 - q)) ^ 2 = (1 - a) * (1 - q) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    nlinarith [hprod, ham]
  nlinarith

theorem k3_k2_face_nonneg {w p1 p2 p3 q : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let H := p1 * p2 * p3 * q
    let T := (1 - q) * ((1 - p1) * (1 - p2) * (1 - p3) +
      p1 * (1 - p2) * (1 - p3) + (1 - p1) * p2 * (1 - p3) + (1 - p1) * (1 - p2) * p3)
    H * T ≤ w * (H + T) := by
  intro H T
  have hH_nn : 0 ≤ H := mul_nonneg (mul_nonneg (mul_nonneg hp1.1 hp2.1) hp3.1) hq.1
  have hT_nn : 0 ≤ T := by
    dsimp only [T]
    refine mul_nonneg (by linarith [hq.2]) ?_
    have h1 := hp1.1; have h1' : 0 ≤ 1 - p1 := by linarith [hp1.2]
    have h2 := hp2.1; have h2' : 0 ≤ 1 - p2 := by linarith [hp2.2]
    have h3 := hp3.1; have h3' : 0 ≤ 1 - p3 := by linarith [hp3.2]
    positivity
  rcases eq_or_lt_of_le (add_nonneg hH_nn hT_nn) with hzero | hpos
  · have hH0 : H = 0 := by linarith
    have hT0 : T = 0 := by linarith
    rw [hH0, hT0]; norm_num
  let a : ℝ := T / (H + T)
  have ha0 : 0 ≤ a := div_nonneg hT_nn hpos.le
  have ha1 : a ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have h1a : 1 - a = H / (H + T) := by dsimp only [a]; field_simp [hpos.ne']; ring
  -- Maclaurin bound on the 3 K₃ variables
  let u : ℝ := (p1 * p2 * p3) ^ ((1 : ℝ) / 3)
  have hprod_nn : 0 ≤ p1 * p2 * p3 := mul_nonneg (mul_nonneg hp1.1 hp2.1) hp3.1
  have hprod_le1 : p1 * p2 * p3 ≤ 1 := mul_le_one₀ (mul_le_one₀ hp1.2 hp2.1 hp2.2) hp3.1 hp3.2
  have hu0 : 0 ≤ u := Real.rpow_nonneg hprod_nn _
  have hu1 : u ≤ 1 := Real.rpow_le_one hprod_nn hprod_le1 (by norm_num)
  have hu3 : u ^ 3 = p1 * p2 * p3 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]; norm_num
  have hu2 : 3 * u ^ 2 ≤ p1 * p2 + p2 * p3 + p3 * p1 := by
    have ham := am_gm_three (mul_nonneg hp1.1 hp2.1) (mul_nonneg hp2.1 hp3.1) (mul_nonneg hp3.1 hp1.1)
    have hrhs : ((p1 * p2) * (p2 * p3) * (p3 * p1)) ^ ((1 : ℝ) / 3) = u ^ 2 := by
      have heq : (p1 * p2) * (p2 * p3) * (p3 * p1) = (p1 * p2 * p3) ^ (2 : ℕ) := by ring
      rw [heq, ← Real.rpow_natCast (p1 * p2 * p3) 2, ← Real.rpow_mul hprod_nn]
      dsimp only [u]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hprod_nn]
      congr 1; norm_num
    rwa [hrhs] at ham
  have hT_poly : (1 - p1) * (1 - p2) * (1 - p3) + p1 * (1 - p2) * (1 - p3) +
      (1 - p1) * p2 * (1 - p3) + (1 - p1) * (1 - p2) * p3 =
      1 - (p1 * p2 + p2 * p3 + p3 * p1) + 2 * (p1 * p2 * p3) := by ring
  have hT_le : T ≤ (1 - q) * (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) := by
    dsimp only [T]; rw [hT_poly]
    have hfac : 3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3 = 1 - 3 * u ^ 2 + 2 * u ^ 3 := by ring
    rw [hfac, hu3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hq.2])
  -- Cauchy-Schwarz pairing into `groupPairsValues 2`!
  let s : ℝ := Real.sqrt (a * q)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_cs := cauchy_sqrt_unit ha0 ha1 hq.1 hq.2
  have hs1 : s ≤ 1 := by linarith [Real.sqrt_nonneg ((1 - a) * (1 - q))]
  have hs_sq : s ^ 2 = a * q := Real.sq_sqrt (mul_nonneg ha0 hq.1)
  have h1s_sq : (1 - a) * (1 - q) ≤ (1 - s) ^ 2 := by
    have hle : Real.sqrt ((1 - a) * (1 - q)) ≤ 1 - s := by linarith
    have hsq := mul_le_mul hle hle (Real.sqrt_nonneg _) (by linarith)
    rw [← sq, Real.sq_sqrt (mul_nonneg (by linarith [ha1]) (by linarith [hq.2])), ← sq] at hsq
    exact hsq
  have hmem : min ((1 - (1 - u)) ^ 3 * s ^ 2)
      ((3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) * (1 - s) ^ 2) ∈ groupPairsValues 2 := by
    refine ⟨1 - u, ⟨by linarith, by linarith⟩, s, ⟨hs0, hs1⟩, ?_⟩
    rfl
  have hbound := hw.2 hmem
  have hH_eq : a * H = (1 - (1 - u)) ^ 3 * s ^ 2 := by
    dsimp only [H]; rw [show 1 - (1 - u) = u by ring, hu3, hs_sq]; ring
  have hT_bound : (1 - a) * T ≤ (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) * (1 - s) ^ 2 := by
    have h1 : (1 - a) * T ≤ (1 - a) * ((1 - q) * (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3)) :=
      mul_le_mul_of_nonneg_left hT_le (by linarith)
    have hpoly_nn : 0 ≤ 3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3 := by
      have : 3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) := by ring
      rw [this]; positivity
    calc (1 - a) * T ≤ ((1 - a) * (1 - q)) * (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) := by linarith
      _ ≤ (1 - s) ^ 2 * (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) :=
        mul_le_mul_of_nonneg_right h1s_sq hpoly_nn
      _ = (3 * (1 - u) ^ 2 - 2 * (1 - u) ^ 3) * (1 - s) ^ 2 := mul_comm _ _
  have hmin_eq : min (a * H) ((1 - a) * T) = H * T / (H + T) := by
    have h1 : a * H = H * T / (H + T) := by dsimp only [a]; ring
    have h2 : (1 - a) * T = H * T / (H + T) := by rw [h1a]; ring
    rw [h1, h2, min_self]
  have hdiv : H * T / (H + T) ≤ w := by
    rw [← hmin_eq]
    exact (min_le_min hH_eq.le hT_bound).trans hbound
  exact (div_le_iff₀ hpos).mp hdiv

theorem k3_k2_face_dual_nonneg {w p1 p2 p3 q : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let T := (1 - p1) * (1 - p2) * (1 - p3) * (1 - q)
    let H := q * (p1 * p2 * p3 + (1 - p1) * p2 * p3 + p1 * (1 - p2) * p3 + p1 * p2 * (1 - p3))
    H * T ≤ w * (H + T) := by
  have h := k3_k2_face_nonneg hw
    (p1 := 1 - p1) (p2 := 1 - p2) (p3 := 1 - p3) (q := 1 - q)
    ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
    ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
    ⟨by linarith [hp3.2], by linarith [hp3.1]⟩
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  dsimp only at h ⊢
  have h1 : (1 - (1 - p1)) = p1 := by ring
  have h2 : (1 - (1 - p2)) = p2 := by ring
  have h3 : (1 - (1 - p3)) = p3 := by ring
  have h4 : (1 - (1 - q)) = q := by ring
  rw [h1, h2, h3, h4] at h
  linarith

/-! ## 3. Exact 1D Bernstein Telescopic Identities & Affine Interpolation in `v` -/

theorem bern2_sub_zero (b0 b1 b2 t : ℝ) :
    (b0 * (1 - t) ^ 2 + b1 * (2 * t * (1 - t)) + b2 * t ^ 2) - b0 =
      t * (2 * (b1 - b0) * (1 - t) + (b2 - b0) * t) := by ring

theorem bern2_sub_one (b0 b1 b2 t : ℝ) :
    (b0 * (1 - t) ^ 2 + b1 * (2 * t * (1 - t)) + b2 * t ^ 2) - b2 =
      (1 - t) * ((b0 - b2) * (1 - t) + 2 * (b1 - b2) * t) := by ring

theorem affine_nonneg_of_endpoints {vlo v vhi S HT : ℝ}
    (hlo : vlo ≤ v) (hhi : v ≤ vhi)
    (h1 : 0 ≤ vlo * S - HT) (h2 : 0 ≤ vhi * S - HT) :
    0 ≤ v * S - HT := by
  by_cases hS : 0 ≤ S <;> nlinarith

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARBase
