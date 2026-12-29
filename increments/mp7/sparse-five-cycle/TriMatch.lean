import HallSparse

/-! Exact three-player Pareto domination, reduction of every K_3 + m' K_2
component (even with arbitrary private crossing dice), closure of |S| ≤ 3
in SignedPair.Witness for all odd n ≥ 5, and the sharpened edge-count
lower bounds for odd n and for the seven-player critical network. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.TriMatch
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section

/-! ## 1. Elementary scalar domination inequalities -/

lemma pair_prod_le_tri {y w : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      y * w ≤ r ^ 3 ∧ (1 - y) * (1 - w) ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
  have hyw0 : 0 ≤ y * w := mul_nonneg hy.1 hw.1
  have hyw1 : y * w ≤ 1 := mul_le_one₀ hy.2 hw.1 hw.2
  let u : ℝ := (y * w) ^ (1 / 6 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hyw0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hyw0 hyw1 (by norm_num)
  have hu6 : u ^ 6 = y * w := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hyw0]
    norm_num
  have hu3 : u ^ 3 = Real.sqrt (y * w) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hyw0 (by positivity)).mpr
    linarith only [hu6, show (u ^ 3) ^ 2 = u ^ 6 by ring]
  let r : ℝ := u ^ 2
  have hr0 : 0 ≤ r := sq_nonneg u
  have hr1 : r ≤ 1 := by nlinarith only [hu0, hu1]
  refine ⟨r, ⟨hr0, hr1⟩, ?_, ?_⟩
  · have : r ^ 3 = y * w := by dsimp [r]; linarith only [hu6, show (u ^ 2) ^ 3 = u ^ 6 by ring]
    exact this.ge
  · have ham : 2 * Real.sqrt (y * w) ≤ y + w := by
      have hsq : 0 ≤ (Real.sqrt y - Real.sqrt w) ^ 2 := sq_nonneg _
      have hs : Real.sqrt y * Real.sqrt w = Real.sqrt (y * w) := (Real.sqrt_mul hy.1 w).symm
      nlinarith only [hsq, hs, Real.sq_sqrt hy.1, Real.sq_sqrt hw.1]
    have h1 : (1 - y) * (1 - w) ≤ (1 - u ^ 3) ^ 2 := by
      rw [hu3]
      nlinarith only [ham, Real.sq_sqrt hyw0]
    have h2 : (1 - u ^ 3) ^ 2 ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
      dsimp [r]
      have hfact : (1 - u ^ 2) ^ 2 * (1 + 2 * u ^ 2) - (1 - u ^ 3) ^ 2 =
          u ^ 3 * (u - 1) ^ 2 * (u + 2) := by ring
      have hnn : 0 ≤ u ^ 3 * (u - 1) ^ 2 * (u + 2) := by positivity
      linarith only [hfact, hnn]
    exact h1.trans h2

lemma and3_le_tri {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      x * y * z ≤ r ^ 3 ∧ 1 - x * y - x * z - y * z + 2 * x * y * z ≤ (1 - r) ^ 2 * (1 + 2 * r) := by
  have h0 : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx.1 hy.1) hz.1
  have h1 : x * y * z ≤ 1 := mul_le_one₀ (mul_le_one₀ hx.2 hy.1 hy.2) hz.1 hz.2
  let r : ℝ := (x * y * z) ^ (1 / 3 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg h0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one h0 h1 (by norm_num)
  have hr3 : r ^ 3 = x * y * z := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hsq : (r ^ 2) ^ 3 = (x * y) * (x * z) * (y * z) := by
    have : (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := by ring
    rw [this, hr3]
    ring
  have hg := Seven.cube_amgm (mul_nonneg hx.1 hy.1) (mul_nonneg hx.1 hz.1) (mul_nonneg hy.1 hz.1) hsq.le
  refine ⟨r, ⟨hr0, hr1⟩, hr3.ge, ?_⟩
  linarith only [hg, hr3]

/-! ## 2. Classification of monotone 2-input Boolean functions & 3-player Pareto bound -/

private lemma mono_bool2_cases (g : Bool → Bool → Bool)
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
  · exact False.elim (by simpa [g10, g11] using h10_11)
  · exact .inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))
  · exact False.elim (by simpa [g01, g11] using h01_11)
  · exact .inr (.inr (.inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])))
  · exact False.elim (by simpa [g01, g11] using h01_11)
  · exact .inr (.inr (.inr (.inr (.inr fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11]))))
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g01] using h00_01)
  · exact False.elim (by simpa [g00, g10] using h00_10)
  · exact False.elim (by simpa [g00, g10] using h00_10)
  · exact False.elim (by simpa [g10, g11] using h10_11)
  · exact .inr (.inl fun a b => by cases a <;> cases b <;> simp [g00, g01, g10, g11])

private def d0 : Die 3 := ⟨{1, 2}, by decide⟩
private def d1 : Die 3 := ⟨{0, 2}, by decide⟩
private def d2 : Die 3 := ⟨{0, 1}, by decide⟩

private lemma die3_cases (d : Die 3) : d = d0 ∨ d = d1 ∨ d = d2 := by
  obtain ⟨s, hs⟩ := d
  have hmem : s ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  have hlist : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{1, 2}, {0, 2}, {0, 1}} := by decide
  rw [hlist] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private def out3 (b0 b1 b2 : Bool) : Outcome 3 :=
  fun d => if d = d0 then b0 else if d = d1 then b1 else b2

private lemma sum_outcome3 (F : Outcome 3 → ℝ) :
    ∑ z : Outcome 3, F z =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, F (out3 b0 b1 b2) := by
  let e : Bool × Bool × Bool ≃ Outcome 3 :=
    { toFun := fun t => out3 t.1 t.2.1 t.2.2
      invFun := fun z => (z d0, z d1, z d2)
      left_inv := fun ⟨b0, b1, b2⟩ => by
        have h10 : d1 ≠ d0 := by decide
        have h20 : d2 ≠ d0 := by decide
        have h21 : d2 ≠ d1 := by decide
        simp [out3, h10, h20, h21]
      right_inv := fun z => by
        funext d
        rcases die3_cases d with rfl | rfl | rfl
        · simp [out3]
        · have : d1 ≠ d0 := by decide
          simp [out3, this]
        · have h20 : d2 ≠ d0 := by decide
          have h21 : d2 ≠ d1 := by decide
          simp [out3, h20, h21] }
  rw [← Equiv.sum_comp e F]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma mass3_out3 (p : Die 3 → I) (b0 b1 b2 : Bool) :
    mass p (out3 b0 b1 b2) =
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 := by
  have h10 : d1 ≠ d0 := by decide
  have h20 : d2 ≠ d0 := by decide
  have h21 : d2 ≠ d1 := by decide
  have hu : (Finset.univ : Finset (Die 3)) = {d0, d1, d2} := by
    ext d; simp [die3_cases d]
  rw [mass_at, hu, Finset.prod_insert (by simp [h10.symm, h20.symm]),
    Finset.prod_pair h21.symm]
  simp [out3, h10, h20, h21, mul_assoc]

/-- Exact Pareto domination for every admissible 3-player binary profile. -/
theorem tri_pareto (p : Die 3 → I) (t : Table 3) (ht : Admissible t) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
      (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
  have h10 : d1 ≠ d0 := by decide
  have h20 : d2 ≠ d0 := by decide
  have h21 : d2 ≠ d1 := by decide
  have hd0_0 : (0 : Fin 3) ∉ d0.val := by decide
  have hd1_1 : (1 : Fin 3) ∉ d1.val := by decide
  have hd2_2 : (2 : Fin 3) ∉ d2.val := by decide
  let x0 : ℝ := (p d0 : ℝ)
  let x1 : ℝ := (p d1 : ℝ)
  let x2 : ℝ := (p d2 : ℝ)
  have hx0 : (p d0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d0).property
  have hx1 : (p d1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d1).property
  have hx2 : (p d2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := (p d2).property
  let g0 : Bool → Bool → Bool := fun a b => decide ((t 0 fun e => out3 false a b e.val : ℝ) = 1)
  let g1 : Bool → Bool → Bool := fun a b => decide ((t 1 fun e => out3 a false b e.val : ℝ) = 1)
  let g2 : Bool → Bool → Bool := fun a b => decide ((t 2 fun e => out3 a b false e.val : ℝ) = 1)
  have eval_t0 (b0 b1 b2 : Bool) : (t 0 fun e => out3 b0 b1 b2 e.val : ℝ) = if g0 b1 b2 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 0 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 0 => out3 false b1 b2 e.val) := by
      funext e
      have hne : e.val ≠ d0 := fun h => hd0_0 (h ▸ e.property)
      simp [out3, hne]
    rw [heq]
    rcases ht.2 0 (fun e => out3 false b1 b2 e.val) with h0 | h1
    · simp [g0, h0]
    · simp [g0, h1]
  have eval_t1 (b0 b1 b2 : Bool) : (t 1 fun e => out3 b0 b1 b2 e.val : ℝ) = if g1 b0 b2 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 1 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 1 => out3 b0 false b2 e.val) := by
      funext e
      have hne : e.val ≠ d1 := fun h => hd1_1 (h ▸ e.property)
      simp [out3, hne]
    rw [heq]
    rcases ht.2 1 (fun e => out3 b0 false b2 e.val) with h0 | h1
    · simp [g1, h0]
    · simp [g1, h1]
  have eval_t2 (b0 b1 b2 : Bool) : (t 2 fun e => out3 b0 b1 b2 e.val : ℝ) = if g2 b0 b1 then 1 else 0 := by
    have heq : (fun e : SeenDie 3 2 => out3 b0 b1 b2 e.val) =
        (fun e : SeenDie 3 2 => out3 b0 b1 false e.val) := by
      funext e
      have hne : e.val ≠ d2 := fun h => hd2_2 (h ▸ e.property)
      rcases die3_cases e.val with h | h | h
      · simp [out3, h]
      · simp [out3, h, h10]
      · exact (hne h).elim
    rw [heq]
    rcases ht.2 2 (fun e => out3 b0 b1 false e.val) with h0 | h1
    · simp [g2, h0]
    · simp [g2, h1]
  have hmono_aux (i : Fin 3) (z z' : Outcome 3)
      (hzz : ∀ e : Die 3, z e = true → z' e = true)
      (h1 : (t i fun e => z e.val : ℝ) = 1) : (t i fun e => z' e.val : ℝ) = 1 := by
    have hm := ht.1 i
    have hle : (t i fun e => z e.val : ℝ) ≤ (t i fun e => z' e.val : ℝ) :=
      hm (fun e => by cases h : z e.val; exact Bool.false_le _; rw [hzz e.val h])
    have hle' : (1 : ℝ) ≤ (t i fun e => z' e.val : ℝ) := h1 ▸ hle
    exact le_antisymm (t i fun e => z' e.val).property.2 hle'
  have hm0 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g0 a b = true → g0 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g0, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 0 (out3 false a b) (out3 false a' b') _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he
    · simp [out3, h10] at he ⊢; exact ha he
    · simp [out3, h20, h21] at he ⊢; exact hb he
  have hm1 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g1 a b = true → g1 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g1, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 1 (out3 a false b) (out3 a' false b') _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he ⊢; exact ha he
    · simp [out3, h10] at he
    · simp [out3, h20, h21] at he ⊢; exact hb he
  have hm2 : ∀ a a' b b' : Bool, (a = true → a' = true) → (b = true → b' = true) →
      g2 a b = true → g2 a' b' = true := by
    intro a a' b b' ha hb hg
    simp only [g2, decide_eq_true_eq] at hg ⊢
    apply hmono_aux 2 (out3 a b false) (out3 a' b' false) _ hg
    intro e he
    rcases die3_cases e with rfl | rfl | rfl
    · simp [out3] at he ⊢; exact ha he
    · simp [out3, h10] at he ⊢; exact hb he
    · simp [out3, h20, h21] at he
  have hH_eq : headPoly p t =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g1 b0 b2 then 1 else 0) *
          (if g2 b0 b1 then 1 else 0)) := by
    unfold headPoly
    rw [sum_outcome3]
    apply Finset.sum_congr rfl; intro b0 _
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    rw [mass3_out3, Fin.prod_univ_three, eval_t0, eval_t1, eval_t2]
  have hT_eq : tailPoly p t =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g1 b0 b2 then 1 else 0) *
          (1 - if g2 b0 b1 then 1 else 0)) := by
    unfold tailPoly
    rw [sum_outcome3]
    apply Finset.sum_congr rfl; intro b0 _
    apply Finset.sum_congr rfl; intro b1 _
    apply Finset.sum_congr rfl; intro b2 _
    rw [mass3_out3, Fin.prod_univ_three, eval_t0, eval_t1, eval_t2]
  have hH0 : 0 ≤ headPoly p t :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z)
      (Finset.prod_nonneg fun i _ => (t i _).property.1)
  have hH1 : headPoly p t ≤ 1 := by
    calc
      headPoly p t ≤ ∑ z : Outcome 3, mass p z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun i _ => (t i _).property.1) (fun i _ => (t i _).property.2))
          (mass_good p z)
      _ = 1 := by simpa [avg] using avg_one p
  have hT0 : 0 ≤ tailPoly p t :=
    Finset.sum_nonneg fun z _ => mul_nonneg (mass_good p z)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (t i _).property.2)
  have hT1 : tailPoly p t ≤ 1 := by
    calc
      tailPoly p t ≤ ∑ z : Outcome 3, mass p z * 1 :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (t i _).property.2)
            (fun i _ => sub_le_self _ (t i _).property.1)) (mass_good p z)
      _ = 1 := by simpa [avg] using avg_one p
  have h_pair_prob (hH : ∃ y w, y ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      headPoly p t ≤ y * w ∧ tailPoly p t ≤ (1 - y) * (1 - w)) :
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
        (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
    obtain ⟨y, w, hy, hw, h1, h2⟩ := hH
    obtain ⟨r, hr, r1, r2⟩ := pair_prod_le_tri hy hw
    exact ⟨r, hr, .inl ⟨h1.trans r1, h2.trans r2⟩⟩
  have h_pair_swap (hH : ∃ y w, y ∈ Set.Icc (0 : ℝ) 1 ∧ w ∈ Set.Icc (0 : ℝ) 1 ∧
      tailPoly p t ≤ y * w ∧ headPoly p t ≤ (1 - y) * (1 - w)) :
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        (headPoly p t ≤ r ^ 3 ∧ tailPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
        (headPoly p t ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ tailPoly p t ≤ r ^ 3) := by
    obtain ⟨y, w, hy, hw, h1, h2⟩ := hH
    obtain ⟨r, hr, r1, r2⟩ := pair_prod_le_tri hy hw
    exact ⟨r, hr, .inr ⟨h2.trans r2, h1.trans r1⟩⟩
  have hite_nn (q : Bool) : 0 ≤ (if q then (1 : ℝ) else 0) := by split <;> norm_num
  have hite_le (q : Bool) : (if q then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
  -- Helper for any case where a player outputs a single die: player i and player j share no die.
  have h_single_avg (g : Bool → Bool → Bool) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      let w := a * b * (if g true true then (1 : ℝ) else 0) +
        a * (1 - b) * (if g true false then 1 else 0) +
        (1 - a) * b * (if g false true then 1 else 0) +
        (1 - a) * (1 - b) * (if g false false then 1 else 0)
      w ∈ Set.Icc (0 : ℝ) 1 ∧
      a * b * (1 - if g true true then (1 : ℝ) else 0) +
        a * (1 - b) * (1 - if g true false then 1 else 0) +
        (1 - a) * b * (1 - if g false true then 1 else 0) +
        (1 - a) * (1 - b) * (1 - if g false false then 1 else 0) = 1 - w := by
    dsimp only
    constructor
    · constructor
      · exact add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) (hite_nn _))
              (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (hite_nn _)))
            (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) (hite_nn _)))
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) (hite_nn _))
      · have hm1 : a * b * (if g true true then (1 : ℝ) else 0) ≤ a * b :=
          mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) (hite_le _)
        have hm2 : a * (1 - b) * (if g true false then (1 : ℝ) else 0) ≤ a * (1 - b) :=
          mul_le_of_le_one_right (mul_nonneg ha.1 (sub_nonneg.mpr hb.2)) (hite_le _)
        have hm3 : (1 - a) * b * (if g false true then (1 : ℝ) else 0) ≤ (1 - a) * b :=
          mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) (hite_le _)
        have hm4 : (1 - a) * (1 - b) * (if g false false then (1 : ℝ) else 0) ≤ (1 - a) * (1 - b) :=
          mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)) (hite_le _)
        linarith only [hm1, hm2, hm3, hm4]
    · ring
  have hterm_le (b0 b1 b2 : Bool) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 * u ≤
      prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 * v :=
    mul_le_mul_of_nonneg_left huv
      (mul_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _))
  have hprod_le (q0 q1 q2 : Bool) :
      (if q0 then (1 : ℝ) else 0) * (if q1 then 1 else 0) * (if q2 then 1 else 0) ≤
      (if q0 then (1 : ℝ) else 0) * (if q1 then 1 else 0) :=
    mul_le_of_le_one_right (mul_nonneg (hite_nn _) (hite_nn _)) (hite_le _)
  have hdrop2H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g1 b0 b2 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _)) (hprod_le _ _ _)
  have hdrop2T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g1 b0 b2 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_le_self _ (hite_nn _)))
  have hdrop1H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g0 b1 b2 then (1 : ℝ) else 0) * (if g2 b0 b1 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (hite_nn (g0 b1 b2)) (hite_nn (g2 b0 b1))) (hite_le (g1 b0 b2))
          linarith only [this])
  have hdrop1T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g0 b1 b2 then (1 : ℝ) else 0) * (1 - if g2 b0 b1 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr (hite_le (g0 b1 b2))) (sub_nonneg.mpr (hite_le (g2 b0 b1))))
            (sub_le_self _ (hite_nn (g1 b0 b2)))
          linarith only [this])
  have hdrop0H : headPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((if g1 b0 b2 then (1 : ℝ) else 0) * (if g2 b0 b1 then 1 else 0)) := by
    rw [hH_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _ (mul_nonneg (mul_nonneg (hite_nn _) (hite_nn _)) (hite_nn _))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (hite_nn (g1 b0 b2)) (hite_nn (g2 b0 b1))) (hite_le (g0 b1 b2))
          linarith only [this])
  have hdrop0T : tailPoly p t ≤
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        prob (p d0) b0 * prob (p d1) b1 * prob (p d2) b2 *
        ((1 - if g1 b0 b2 then (1 : ℝ) else 0) * (1 - if g2 b0 b1 then 1 else 0)) := by
    rw [hT_eq]
    exact Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ =>
      hterm_le b0 b1 b2 _ _
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hite_le _)) (sub_nonneg.mpr (hite_le _)))
          (sub_nonneg.mpr (hite_le _)))
        (by
          have := mul_le_of_le_one_right
            (mul_nonneg (sub_nonneg.mpr (hite_le (g1 b0 b2))) (sub_nonneg.mpr (hite_le (g2 b0 b1))))
            (sub_le_self _ (hite_nn (g0 b1 b2)))
          linarith only [this])
  -- Split all 6 monotone cases for g0, g1, g2.
  rcases mono_bool2_cases g0 hm0 with c0 | c0 | c0 | c0 | c0 | c0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
    rw [hH_eq]; simp [c0]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
    rw [hT_eq]; simp [c0]
  · -- g0 b1 b2 = b1 (reads d1 only), independent from g1 (reads d0, d2).
    obtain ⟨hw, hcw⟩ := h_single_avg g1 x0 x2 hx0 hx2
    apply h_pair_prob
    refine ⟨x1, _, hx1, hw, ?_, ?_⟩
    · refine hdrop2H.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [← hcw]
      refine hdrop2T.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
  · -- g0 b1 b2 = b2 (reads d2 only), independent from g2 (reads d0, d1).
    obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
    apply h_pair_prob
    refine ⟨x2, _, hx2, hw, ?_, ?_⟩
    · refine hdrop1H.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [← hcw]
      refine hdrop1T.trans_eq ?_
      simp only [c0, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
      ring
  · -- g0 = and
    rcases mono_bool2_cases g1 hm1 with c1 | c1 | c1 | c1 | c1 | c1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
      rw [hH_eq]; simp [c1]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
      rw [hT_eq]; simp [c1]
    · -- g1 = fst (d0), independent from g0 (d1, d2).
      obtain ⟨hw, hcw⟩ := h_single_avg g0 x1 x2 hx1 hx2
      apply h_pair_prob
      refine ⟨x0, _, hx0, hw, ?_, ?_⟩
      · refine hdrop2H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [← hcw]
        refine hdrop2T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
    · -- g1 = snd (d2), independent from g2 (d0, d1).
      obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
      apply h_pair_prob
      refine ⟨x2, _, hx2, hw, ?_, ?_⟩
      · refine hdrop0H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [← hcw]
        refine hdrop0T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]
        ring
    · -- g0 = and, g1 = and
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · -- g2 = fst (d0), independent from g0 (d1, d2)
        apply h_pair_prob
        refine ⟨x0, x1 * x2, hx0, ⟨mul_nonneg hx1.1 hx2.1, mul_le_one₀ hx1.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- g2 = snd (d1), independent from g1 (d0, d2)
        apply h_pair_prob
        refine ⟨x1, x0 * x2, hx1, ⟨mul_nonneg hx0.1 hx2.1, mul_le_one₀ hx0.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- (and, and, and)
        obtain ⟨r, hr, r1, r2⟩ := and3_le_tri hx0 hx1 hx2
        refine ⟨r, hr, .inl ⟨?_, ?_⟩⟩
        · rw [hH_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.and_self, Bool.and_false, Bool.false_and, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          linarith only [r1]
        · rw [hT_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.and_self, Bool.and_false, Bool.false_and, sub_self, sub_zero,
            mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq :
              x0 * (1 - x1) * (1 - x2) + (1 - x0) * x1 * (1 - x2) +
              (1 - x0) * (1 - x1) * x2 + (1 - x0) * (1 - x1) * (1 - x2) =
              1 - x0 * x1 - x0 * x2 - x1 * x2 + 2 * x0 * x1 * x2 := by ring
          nlinarith only [r2, heq]
      · -- (and, and, or): H = x0*x1*x2 ≤ x0*x1, T = (1-x0)*(1-x1)
        apply h_pair_prob
        refine ⟨x0, x1, hx0, hx1, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]
          exact mul_le_of_le_one_right (mul_nonneg hx0.1 hx1.1) hx2.2
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]
          nlinarith only [hx0.2, hx1.2, hx2.1, hx2.2]
    · -- g0 = and, g1 = or
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_prob
        refine ⟨x0, x1 * x2, hx0, ⟨mul_nonneg hx1.1 hx2.1, mul_le_one₀ hx1.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · refine hdrop1H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop1T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · apply h_pair_swap
        refine ⟨1 - x1, (1 - x0) * (1 - x2), ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx0.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · refine hdrop0T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop0H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · -- (and, or, and): H = x0*x1*x2 ≤ x0*x2, T = (1-x0)*(1-x2)
        apply h_pair_prob
        refine ⟨x0, x2, hx0, hx2, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x2]
          calc
            (p d0 : ℝ) * (p d1 : ℝ) * (p d2 : ℝ) = ((p d0 : ℝ) * (p d2 : ℝ)) * (p d1 : ℝ) := by ring
            _ ≤ (p d0 : ℝ) * (p d2 : ℝ) := mul_le_of_le_one_right (mul_nonneg hx0.1 hx2.1) hx1.2
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x2]; linarith only []
      · -- (and, or, or): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x1)*(1-x2), H = x1*x2
        apply h_pair_swap
        refine ⟨1 - x1, 1 - x2, ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x1, x2]
          calc
            (1 - (p d0 : ℝ)) * (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))
              = (1 - (p d0 : ℝ)) * ((1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))) := by ring
            _ ≤ (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ)) :=
              mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2)) (sub_le_self _ hx0.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x1, x2]; linarith only []
  · -- g0 = or
    rcases mono_bool2_cases g1 hm1 with c1 | c1 | c1 | c1 | c1 | c1
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
      rw [hH_eq]; simp [c1]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
      rw [hT_eq]; simp [c1]
    · obtain ⟨hw, hcw⟩ := h_single_avg g0 x1 x2 hx1 hx2
      apply h_pair_prob
      refine ⟨x0, _, hx0, hw, ?_, ?_⟩
      · refine hdrop2H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
      · rw [← hcw]
        refine hdrop2T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
    · obtain ⟨hw, hcw⟩ := h_single_avg g2 x0 x1 hx0 hx1
      apply h_pair_prob
      refine ⟨x2, _, hx2, hw, ?_, ?_⟩
      · refine hdrop0H.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
      · rw [← hcw]
        refine hdrop0T.trans_eq ?_
        simp only [c0, c1, Fintype.sum_bool, prob, x0, x1, x2, Bool.false_eq_true, ↓reduceIte]; ring
    · -- g0 = or, g1 = and
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_swap
        refine ⟨1 - x0, (1 - x1) * (1 - x2), ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx1.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · refine hdrop1T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop1H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · apply h_pair_prob
        refine ⟨x1, x0 * x2, hx1, ⟨mul_nonneg hx0.1 hx2.1, mul_le_one₀ hx0.2 hx2.1 hx2.2⟩, ?_, ?_⟩
        · refine hdrop0H.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
        · refine hdrop0T.trans_eq ?_
          simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; ring
      · -- (or, and, and): H = x0*x1*x2 ≤ x1*x2, T = (1-x1)*(1-x2)
        apply h_pair_prob
        refine ⟨x1, x2, hx1, hx2, ?_, ?_⟩
        · rw [hH_eq]; simp [c0, c1, c2, prob, x1, x2]
          calc
            (p d0 : ℝ) * (p d1 : ℝ) * (p d2 : ℝ) = (p d0 : ℝ) * ((p d1 : ℝ) * (p d2 : ℝ)) := by ring
            _ ≤ (p d1 : ℝ) * (p d2 : ℝ) := mul_le_of_le_one_left (mul_nonneg hx1.1 hx2.1) hx0.2
        · rw [hT_eq]; simp [c0, c1, c2, prob, x1, x2]; linarith only []
      · -- (or, and, or): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x0)*(1-x2), H = x0*x2
        apply h_pair_swap
        refine ⟨1 - x0, 1 - x2, ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x2]
          calc
            (1 - (p d0 : ℝ)) * (1 - (p d1 : ℝ)) * (1 - (p d2 : ℝ))
              = ((1 - (p d0 : ℝ)) * (1 - (p d2 : ℝ))) * (1 - (p d1 : ℝ)) := by ring
            _ ≤ (1 - (p d0 : ℝ)) * (1 - (p d2 : ℝ)) :=
              mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2)) (sub_le_self _ hx1.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x2]; linarith only []
    · -- g0 = or, g1 = or
      rcases mono_bool2_cases g2 hm2 with c2 | c2 | c2 | c2 | c2 | c2
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, .inl ⟨?_, by linarith only [hT1]⟩⟩
        rw [hH_eq]; simp [c2]
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, .inl ⟨by linarith only [hH1], ?_⟩⟩
        rw [hT_eq]; simp [c2]
      · apply h_pair_swap
        refine ⟨1 - x0, (1 - x1) * (1 - x2), ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx1.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx1.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · apply h_pair_swap
        refine ⟨1 - x1, (1 - x0) * (1 - x2), ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩,
          ⟨mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx2.2),
           mul_le_one₀ (sub_le_self _ hx0.1) (sub_nonneg.mpr hx2.2) (sub_le_self _ hx2.1)⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
        · rw [hH_eq]; simp [c0, c1, c2, Fintype.sum_bool, prob, x0, x1, x2]; linarith only []
      · -- (or, or, and): swap! T = (1-x0)*(1-x1)*(1-x2) ≤ (1-x0)*(1-x1), H = x0*x1
        apply h_pair_swap
        refine ⟨1 - x0, 1 - x1, ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩,
          ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩, ?_, ?_⟩
        · rw [hT_eq]; simp [c0, c1, c2, prob, x0, x1]
          exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hx0.2) (sub_nonneg.mpr hx1.2)) (sub_le_self _ hx2.1)
        · rw [hH_eq]; simp [c0, c1, c2, prob, x0, x1]; linarith only []
      · -- (or, or, or)
        let y0 := 1 - x0; let y1 := 1 - x1; let y2 := 1 - x2
        have hy0 : y0 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx0.2, sub_le_self _ hx0.1⟩
        have hy1 : y1 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx1.2, sub_le_self _ hx1.1⟩
        have hy2 : y2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx2.2, sub_le_self _ hx2.1⟩
        obtain ⟨r, hr, r1, r2⟩ := and3_le_tri hy0 hy1 hy2
        refine ⟨r, hr, .inr ⟨?_, ?_⟩⟩
        · rw [hH_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.or_self, Bool.or_true, Bool.true_or, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq :
              x0 * x1 * x2 + x0 * x1 * (1 - x2) + x0 * (1 - x1) * x2 + (1 - x0) * x1 * x2 =
              1 - y0 * y1 - y0 * y2 - y1 * y2 + 2 * y0 * y1 * y2 := by dsimp [y0, y1, y2]; ring
          nlinarith only [r2, heq]
        · rw [hT_eq]; simp only [c0, c1, c2, Fintype.sum_bool, prob, Bool.false_eq_true, ↓reduceIte,
            Bool.or_self, Bool.or_true, Bool.true_or, sub_self, sub_zero,
            mul_one, mul_zero, zero_mul, add_zero, zero_add]
          have heq : (1 - x0) * (1 - x1) * (1 - x2) = y0 * y1 * y2 := rfl
          linarith only [r1, heq]

/-- Any 3-player subset T (even with arbitrary private dice shared with Sᶜ)
is dominated by the group-of-three Pareto curve. -/
theorem col_tri_pareto {n : ℕ} (p : Die n → I) (t : Table n) {T : Finset (Fin n)}
    (hT : T.card = 3) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      (col p t T true ≤ r ^ 3 ∧ col p t T false ≤ (1 - r) ^ 2 * (1 + 2 * r)) ∨
      (col p t T true ≤ (1 - r) ^ 2 * (1 + 2 * r) ∧ col p t T false ≤ r ^ 3) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT
  let e : Fin 3 → Fin n := ![a, b, c]
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, hab.symm, hac.symm, hbc.symm]
  let mapD : Die 3 → Die n := fun d =>
    ⟨d.val.image e, by rw [Finset.card_image_of_injective _ he_inj, d.property]⟩
  have mapD_inj : Function.Injective mapD := by
    intro d d' h
    have hv := congrArg Subtype.val h
    exact Subtype.ext (Finset.image_injective he_inj hv)
  have mapD_mem (i : Fin 3) (d : Die 3) : e i ∈ (mapD d).val ↔ i ∈ d.val := by
    simp [mapD, he_inj.eq_iff]
  let e0 : Die n := mapD d0
  let e1 : Die n := mapD d1
  let e2 : Die n := mapD d2
  have he10 : e1 ≠ e0 := fun h => by have := mapD_inj h; revert this; decide
  have he20 : e2 ≠ e0 := fun h => by have := mapD_inj h; revert this; decide
  have he21 : e2 ≠ e1 := fun h => by have := mapD_inj h; revert this; decide
  let p3 : Die 3 → I := fun d => p (mapD d)
  let patch3 (z : Outcome 3) (w : Outcome n) : Outcome n := fun d =>
    if d = e0 then z d0 else if d = e1 then z d1 else if d = e2 then z d2 else w d
  let t3 : Table 3 := fun i r =>
    let z : Outcome 3 := fun d => if h : i ∈ d.val then r ⟨d, h⟩ else false
    ⟨avg p (fun w => (t (e i) (fun d => patch3 z w d.val) : ℝ)),
      avg_nonneg (fun _ => (t (e i) _).property.1) p,
      (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (t (e i) _).property.2 (mass_good p w)).trans_eq
        (by simpa [avg] using avg_one p)⟩
  have hface_avg (i : Fin 3) (z : Outcome 3) (b : Bool) :
      avg p (fun w => face b (t (e i) (fun d => patch3 z w d.val))) =
      face b (t3 i fun d => z d.val) := by
    have hpatch_eq (w : Outcome n) :
        t (e i) (fun d => patch3 z w d.val) =
        t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) := by
      congr 1; funext d
      dsimp only [patch3]
      by_cases h0 : d.val = e0
      · have hi0 : i ∈ d0.val := (mapD_mem i d0).mp (show e i ∈ e0.val by rw [← h0]; exact d.property)
        simp [h0, hi0]
      by_cases h1 : d.val = e1
      · have hi1 : i ∈ d1.val := (mapD_mem i d1).mp (show e i ∈ e1.val by rw [← h1]; exact d.property)
        simp [h1, he10, hi1]
      by_cases h2 : d.val = e2
      · have hi2 : i ∈ d2.val := (mapD_mem i d2).mp (show e i ∈ e2.val by rw [← h2]; exact d.property)
        simp [h2, he20, he21, hi2]
      simp [h0, h1, h2]
    cases b
    · simp only [face, Bool.false_eq_true, ↓reduceIte, t3]
      change avg p (fun w => 1 - (t (e i) (fun d => patch3 z w d.val) : ℝ)) =
        1 - avg p (fun w => (t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) : ℝ))
      unfold avg
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show ∑ w, mass p w = 1 by simpa [avg] using avg_one p]
      congr 1; apply Finset.sum_congr rfl; intro w _
      rw [hpatch_eq w]
    · simp only [face, ↓reduceIte, t3]
      change avg p (fun w => (t (e i) (fun d => patch3 z w d.val) : ℝ)) =
        avg p (fun w => (t (e i) (fun d => patch3 (fun q => if h : i ∈ q.val then z q else false) w d.val) : ℝ))
      unfold avg
      apply Finset.sum_congr rfl; intro w _
      dsimp only; rw [hpatch_eq w]
  -- Helper: pinning a die d preserves avg of any function ignoring d.
  have pin_ign {g : Outcome n → ℝ} {d : Die n}
      (hg : ∀ x y, (∀ q ≠ d, x q = y q) → g x = g y) (q : Die n → I) (s : Bool) :
      avg (pin q d s) g = avg q g := by
    unfold avg
    rw [← finite_integral _ g, ← finite_integral _ g]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun u => hg _ _ fun x hx => ?_
    simp only [bits, pin, Function.update_of_ne hx]
  -- Helper: for any fixed z : Outcome 3, the 3 patched factors are mutually independent under p.
  have patch3_indep (z : Outcome 3) (bl : Bool) :
      avg p (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 z w d.val))) =
      ∏ i : Fin 3, avg p (fun w => face bl (t (e i) (fun d => patch3 z w d.val))) := by
    have hread (i : Fin 3) (w u : Outcome n)
        (hwu : ∀ d : Die n, e i ∈ d.val → d ≠ e0 → d ≠ e1 → d ≠ e2 → w d = u d) :
        face bl (t (e i) (fun d => patch3 z w d.val)) =
        face bl (t (e i) (fun d => patch3 z u d.val)) := by
      congr 1; congr 1; funext d
      dsimp only [patch3]
      by_cases h0 : d.val = e0
      · simp [h0]
      by_cases h1 : d.val = e1
      · simp [h1]
      by_cases h2 : d.val = e2
      · simp [h2]
      simp [h0, h1, h2, hwu d.val d.property h0 h1 h2]
    have hrec : ∀ (k : ℕ) (q : Die n → I), (live q).card = k →
        avg q (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 z w d.val))) =
        ∏ i : Fin 3, avg q (fun w => face bl (t (e i) (fun d => patch3 z w d.val))) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro q hqk
        by_cases hl : live q = ∅
        · obtain ⟨w, hw⟩ := pure_law hl; simp only [hw]
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        have hIH (s : Bool) := ih (live (pin q d s)).card (hqk ▸ pin_live hd s) (pin q d s) rfl
        rw [avg_split q d, hIH false, hIH true]
        by_cases htri : d = e0 ∨ d = e1 ∨ d = e2
        · have hign (i : Fin 3) (s : Bool) :
              avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
              avg q (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) := by
            apply pin_ign
            intro x y hxy
            apply hread i x y
            intro x' _ h0 h1 h2
            exact hxy x' (by rcases htri with rfl | rfl | rfl <;> assumption)
          simp only [hign]; ring
        · push Not at htri
          by_cases hhit : ∃ i : Fin 3, e i ∈ d.val
          · obtain ⟨i₀, hi₀⟩ := hhit
            have hother (j : Fin 3) (hj : j ≠ i₀) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) =
                avg q (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) := by
              apply pin_ign
              intro x y hxy
              apply hread j x y
              intro x' hx' h0 h1 h2
              by_cases hx'd : x' = d
              · exfalso
                subst x'
                have hd_eq := die_pair_eq hi₀ hx' (fun h => hj (he_inj h.symm))
                let d3 : Die 3 := ⟨{i₀, j}, Finset.card_pair hj.symm⟩
                have hd_map : d = mapD d3 := Subtype.ext (by simp [mapD, d3, hd_eq])
                rcases die3_cases d3 with h | h | h
                · exact htri.1 (hd_map.trans (congrArg mapD h))
                · exact htri.2.1 (hd_map.trans (congrArg mapD h))
                · exact htri.2.2 (hd_map.trans (congrArg mapD h))
              · exact hxy x' hx'd
            have hprod (s : Bool) :
                ∏ i : Fin 3, avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
                avg (pin q d s) (fun w => face bl (t (e i₀) (fun x => patch3 z w x.val))) *
                ∏ j ∈ Finset.univ.erase i₀, avg q (fun w => face bl (t (e j) (fun x => patch3 z w x.val))) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              congr 1
              exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1 s
            rw [hprod false, hprod true,
              ← Finset.mul_prod_erase Finset.univ (fun i => avg q _) (Finset.mem_univ i₀),
              avg_split q d (fun w => face bl (t (e i₀) (fun x => patch3 z w x.val)))]
            ring
          · push Not at hhit
            have hign (i : Fin 3) (s : Bool) :
                avg (pin q d s) (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) =
                avg q (fun w => face bl (t (e i) (fun x => patch3 z w x.val))) := by
              apply pin_ign
              intro x y hxy
              apply hread i x y
              intro x' hx' _ _ _
              exact hxy x' (fun h => hhit i (h ▸ hx'))
            simp only [hign]; ring
    exact hrec (live p).card p rfl
  -- Match col p t T bl with col p3 t3 univ bl by splitting p on e0, e1, e2.
  have hcol_eq (bl : Bool) :
      col p t T bl = ∑ z : Outcome 3, mass p3 z * ∏ i : Fin 3, face bl (t3 i fun d => z d.val) := by
    have heval (b0 b1 b2 : Bool) :
        avg (pin (pin (pin p e0 b0) e1 b1) e2 b2) (unanimous t T bl) =
        avg p (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 (out3 b0 b1 b2) w d.val))) := by
      have hpin_eq : avg (pin (pin (pin p e0 b0) e1 b1) e2 b2) (unanimous t T bl) =
          avg (pin (pin (pin p e0 b0) e1 b1) e2 b2)
            (fun w => ∏ i : Fin 3, face bl (t (e i) (fun d => patch3 (out3 b0 b1 b2) w d.val))) := by
        unfold avg
        apply Finset.sum_congr rfl; intro w _
        rcases (mass_good _ w).eq_or_lt with hz | hz
        · rw [← hz, zero_mul, zero_mul]
        congr 1
        have hw0 : w e0 = b0 := by
          have hh := support.mp hz e0
          simp [pin, he10.symm, he20.symm] at hh
          cases b0 <;> cases h : w e0 <;> simp [h, prob] at hh ⊢
        have hw1 : w e1 = b1 := by
          have hh := support.mp hz e1
          simp [pin, he21.symm] at hh
          cases b1 <;> cases h : w e1 <;> simp [h, prob] at hh ⊢
        have hw2 : w e2 = b2 := by
          have hh := support.mp hz e2
          simp [pin] at hh
          cases b2 <;> cases h : w e2 <;> simp [h, prob] at hh ⊢
        have hpw : patch3 (out3 b0 b1 b2) w = w := by
          funext d
          dsimp only [patch3, out3]
          by_cases h0 : d = e0
          · subst d; simp [hw0]
          by_cases h1 : d = e1
          · subst d
            have h10 : d1 ≠ d0 := by decide
            simp only [he10, h10, ↓reduceIte, hw1]
          by_cases h2 : d = e2
          · subst d
            have h20 : d2 ≠ d0 := by decide
            have h21 : d2 ≠ d1 := by decide
            simp only [he20, he21, h20, h21, ↓reduceIte, hw2]
          simp [h0, h1, h2]
        dsimp only
        rw [hpw, unanimous, hTeq, Fin.prod_univ_three,
          Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
        simp [e, mul_assoc]
      rw [hpin_eq]
      have hign_d (d : Die n) (hd : d = e0 ∨ d = e1 ∨ d = e2) (q : Die n → I) (s : Bool) :
          avg (pin q d s) (fun w => ∏ i : Fin 3, face bl (t (e i) (fun x => patch3 (out3 b0 b1 b2) w x.val))) =
          avg q (fun w => ∏ i : Fin 3, face bl (t (e i) (fun x => patch3 (out3 b0 b1 b2) w x.val))) := by
        apply pin_ign; intro x y hxy
        apply Finset.prod_congr rfl; intro i _
        congr 1; congr 1; funext x'
        dsimp only [patch3]
        by_cases h0 : x'.val = e0
        · simp [h0]
        by_cases h1 : x'.val = e1
        · simp [h1]
        by_cases h2 : x'.val = e2
        · simp [h2]
        simp [h0, h1, h2, hxy x'.val (by rcases hd with rfl | rfl | rfl <;> assumption)]
      rw [hign_d e2 (.inr (.inr rfl)), hign_d e1 (.inr (.inl rfl)), hign_d e0 (.inl rfl)]
    rw [sum_outcome3]
    unfold col
    rw [avg_split p e0]
    rw [avg_split (pin p e0 false) e1, avg_split (pin p e0 true) e1]
    rw [avg_split (pin (pin p e0 false) e1 false) e2,
      avg_split (pin (pin p e0 false) e1 true) e2,
      avg_split (pin (pin p e0 true) e1 false) e2,
      avg_split (pin (pin p e0 true) e1 true) e2]
    simp_rw [heval, patch3_indep, hface_avg, mass3_out3]
    simp only [pin, Function.update_of_ne he10, Function.update_of_ne he20,
      Function.update_of_ne he21, Fintype.sum_bool, prob, p3, e0, e1, e2,
      Bool.false_eq_true, ↓reduceIte]
    ring
  obtain ⟨q3, u3, hu3, hH, hT⟩ :=
    Pareto.dominate (n := 3) (by decide) (bprofile p3 t3) (bprofile_meas p3 t3)
  rw [head_eq, show headPoly p3 t3 = col p t T true from (hcol_eq true).symm] at hH
  rw [tail_eq, show tailPoly p3 t3 = col p t T false from (hcol_eq false).symm] at hT
  obtain ⟨r, hr, hdom⟩ := tri_pareto q3 u3 hu3
  refine ⟨r, hr, ?_⟩
  rcases hdom with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact .inl ⟨hH.trans a1, hT.trans a2⟩
  · exact .inr ⟨hH.trans a1, hT.trans a2⟩

/-! ## 3. Exact factorization of TriMatch and reduction to groupPairsValues -/

lemma col_pair_sum_le_one {n : ℕ} (p : Die n → I) (t : Table n) {x y : Fin n} (hxy : x ≠ y) :
    col p t {x, y} true + col p t {x, y} false ≤ 1 := by
  unfold col avg
  rw [← Finset.sum_add_distrib]
  calc
    ∑ z, (mass p z * unanimous t {x, y} true z + mass p z * unanimous t {x, y} false z)
      ≤ ∑ z, mass p z * 1 := by
        apply Finset.sum_le_sum; intro z _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (mass_good p z)
        unfold unanimous
        rw [Finset.prod_pair hxy, Finset.prod_pair hxy]
        simp only [face, Bool.false_eq_true, ↓reduceIte]
        have hx := (t x fun d => z d.val).property
        have hy := (t y fun d => z d.val).property
        nlinarith only [hx.1, hx.2, hy.1, hy.2]
    _ = 1 := by simpa [avg] using avg_one p

lemma col_union_sep {n : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hn : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (b : Bool) :
    col p t (A ∪ B) b = col p t A b * col p t B b := by
  have he (z : Outcome n) : unanimous t (A ∪ B) b z = unanimous t A b z * unanimous t B b z := by
    unfold unanimous; exact Finset.prod_union hAB
  have hrec : ∀ (k : ℕ) (q : Die n → I), (live q).card = k →
      (∀ i ∈ A, ∀ j ∈ B, ¬ Adj q i j) →
      avg q (fun z => unanimous t A b z * unanimous t B b z) =
      avg q (unanimous t A b) * avg q (unanimous t B b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hqk hq
      by_cases h0 : live q = ∅
      · obtain ⟨z, hz⟩ := pure_law h0; simp only [hz]
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hq_pin (s : Bool) : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj (pin q d s) i j := by
        intro i hi j hj ⟨e, he, hie, hje, hne⟩
        have he' : e ∈ live q := by
          by_cases hed : e = d
          · subst e; cases s <;> simp [pin, mem_live] at he
          · simpa [pin, mem_live, Function.update_of_ne hed] using he
        exact hq i hi j hj ⟨e, he', hie, hje, hne⟩
      have hIH (s : Bool) := ih (live (pin q d s)).card (hqk ▸ pin_live hd s) (pin q d s) rfl (hq_pin s)
      rw [avg_split q d, hIH false, hIH true]
      have hread (C : Finset (Fin n)) (hC : Disjoint C d.val) (s : Bool) :
          avg (pin q d s) (unanimous t C b) = avg q (unanimous t C b) := by
        apply reads_pin_avg (A := C) _ q hC s
        intro z u hzu
        unfold unanimous
        apply Finset.prod_congr rfl; intro i hi
        exact congrArg (face b) (congrArg (t i) (funext fun e => hzu e.val ⟨i, hi, e.property⟩))
      by_cases hA : Disjoint A d.val
      · rw [hread A hA false, hread A hA true, avg_split q d (unanimous t B b)]; ring
      · have hB : Disjoint B d.val := by
          apply Finset.disjoint_left.mpr; intro j hj hjd
          obtain ⟨i, hi, hid⟩ := Finset.not_disjoint_iff.mp hA
          have hne : i ≠ j := fun heq => Finset.disjoint_left.mp hAB hi (heq ▸ hj)
          exact hq i hi j hj ⟨d, hd, hid, hjd, hne⟩
        rw [hread B hB false, hread B hB true, avg_split q d (unanimous t A b)]; ring
  unfold col
  rw [show unanimous t (A ∪ B) b = fun z => unanimous t A b z * unanimous t B b z from funext he]
  exact hrec (live p).card p rfl hn

lemma match_peel_bound {n : ℕ} (p : Die n → I) (t : Table n) {S R : Finset (Fin n)}
    (hRS : R ⊆ S) (hdeg : ∀ x ∈ R, (adjSet p S x).card = 1)
    (hsep : ∀ x ∈ R, ∀ y ∈ S \ R, ¬ Adj p x y) (a : I) (k : ℕ) :
    ∃ (u : I) (r : ℕ), R.card = 2 * r ∧ ∀ b,
      prob a b ^ k * col p t R b ≤ prob u b ^ (k + r) := by
  by_cases h0 : R = ∅
  · subst R
    refine ⟨a, 0, by simp, fun b => ?_⟩
    have : col p t ∅ b = 1 := by
      change avg p (unanimous t ∅ b) = 1
      have he : unanimous t ∅ b = fun _ => (1 : ℝ) := funext fun _ => by simp [unanimous]
      rw [he, avg_one]
    rw [this, mul_one, add_zero]
  obtain ⟨x, hxR⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (hdeg x hxR)
  have hy_mem : y ∈ adjSet p S x := by rw [hy_eq]; simp
  obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
  have hyR : y ∈ R := by
    by_contra hyn
    exact hsep x hxR y (Finset.mem_sdiff.mpr ⟨hyS, hyn⟩) hxy
  have hy_eq_nbr : adjSet p S y = {x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hRS hxR, hxy.symm⟩)
    · rw [hdeg y hyR, Finset.card_singleton]
  let R' := R \ {x, y}
  have hsub : {x, y} ⊆ R := Finset.insert_subset hxR (Finset.singleton_subset_iff.mpr hyR)
  have hR_eq : {x, y} ∪ R' = R := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint {x, y} R' := Finset.disjoint_sdiff
  have hpair_sep : ∀ i ∈ ({x, y} : Finset (Fin n)), ∀ j ∈ R', ¬ Adj p i j := by
    intro i hi j hj hadj
    have hjR : j ∈ R := (Finset.mem_sdiff.mp hj).1
    have hjn : j ∉ ({x, y} : Finset (Fin n)) := (Finset.mem_sdiff.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hjn
    push Not at hjn
    rcases hi with hi_eq | hi_eq
    · rw [hi_eq] at hadj
      have hm : j ∈ adjSet p S x := mem_adjSet.mpr ⟨hRS hjR, hadj⟩
      rw [hy_eq, Finset.mem_singleton] at hm; exact hjn.2 hm
    · rw [hi_eq] at hadj
      have hm : j ∈ adjSet p S y := mem_adjSet.mpr ⟨hRS hjR, hadj⟩
      rw [hy_eq_nbr, Finset.mem_singleton] at hm; exact hjn.1 hm
  have hR'_sep : ∀ i ∈ R', ∀ j ∈ S \ R', ¬ Adj p i j := by
    intro i hi j hj hadj
    obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
    by_cases hjR : j ∈ R
    · have hjp : j ∈ ({x, y} : Finset (Fin n)) := by
        by_contra hc; exact hjn (Finset.mem_sdiff.mpr ⟨hjR, hc⟩)
      exact hpair_sep j hjp i hi hadj.symm
    · exact hsep i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mpr ⟨hjS, hjR⟩) hadj
  have hR'_card : R'.card < R.card := by
    have hcard_eq : R'.card + ({x, y} : Finset (Fin n)).card = R.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy.ne] at hcard_eq
    omega
  have hsum := col_pair_sum_le_one p t hxy.ne
  let c : I := ⟨col p t {x, y} true, col_nn _ _ _ _,
    by linarith only [hsum, col_nn p t {x, y} false]⟩
  have hpair_le (b : Bool) : col p t {x, y} b ≤ prob c b := by
    cases b
    · simp only [prob, Bool.false_eq_true, ↓reduceIte, c]; linarith only [hsum]
    · simp only [prob, ↓reduceIte, c]; exact le_rfl
  obtain ⟨u1, hu1⟩ := equalize a c k
  obtain ⟨u, r, hr, hdom⟩ := match_peel_bound p t (Finset.sdiff_subset.trans hRS)
    (fun z hz => hdeg z (Finset.mem_sdiff.mp hz).1) hR'_sep u1 (k + 1)
  refine ⟨u, r + 1, ?_, fun b => ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hxy.ne] at this
    omega
  · rw [← hR_eq, col_union_sep p t hdisj hpair_sep b]
    calc
      prob a b ^ k * (col p t {x, y} b * col p t R' b)
        = (prob a b ^ k * col p t {x, y} b) * col p t R' b := by ring
      _ ≤ (prob a b ^ k * prob c b) * col p t R' b :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpair_le b) (pow_nonneg (prob_nonneg a b) k))
            (col_nn _ _ _ _)
      _ ≤ prob u1 b ^ (k + 1) * col p t R' b :=
          mul_le_mul_of_nonneg_right (hu1 b) (col_nn _ _ _ _)
      _ ≤ prob u b ^ (k + 1 + r) := hdom b
      _ = prob u b ^ (k + (r + 1)) := by congr 1; omega
termination_by R.card

theorem tri_match_le_greatest {n m m' k : ℕ} (p : Die n → I) (t : Table n)
    {S : Finset (Fin n)} (hs : n = S.card + 2 * k) (hS : S.card = 2 * m' + 3)
    (hm : m = (n - 3) / 2) (htm : TriMatch p S) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues m) w) :
    floorPay p t S k a ≤ w := by
  obtain ⟨T, hTS, hT3, _, hsep, hdeg⟩ := htm
  let R := S \ T
  have hTR_union : T ∪ R = S := Finset.union_sdiff_of_subset hTS
  have hTR_disj : Disjoint T R := Finset.disjoint_sdiff
  have hR_sep : ∀ x ∈ R, ∀ y ∈ S \ R, ¬ Adj p x y := by
    intro x hx y hy hadj
    obtain ⟨hyS, hyn⟩ := Finset.mem_sdiff.mp hy
    have hyT : y ∈ T := by by_contra hc; exact hyn (Finset.mem_sdiff.mpr ⟨hyS, hc⟩)
    exact hsep y hyT x hx hadj.symm
  obtain ⟨u, r, hr, hmatch⟩ := match_peel_bound p t Finset.sdiff_subset hdeg hR_sep a k
  have hkm : k + r = m := by
    have := Finset.card_sdiff_add_card_eq_card hTS
    omega
  rw [hkm] at hmatch
  have hfac (b : Bool) : prob a b ^ k * col p t S b ≤ prob u b ^ m * col p t T b := by
    rw [← hTR_union, col_union_sep p t hTR_disj hsep b]
    calc
      prob a b ^ k * (col p t T b * col p t R b)
        = (prob a b ^ k * col p t R b) * col p t T b := by ring
      _ ≤ prob u b ^ m * col p t T b := mul_le_mul_of_nonneg_right (hmatch b) (col_nn _ _ _ _)
  obtain ⟨x, hx, htri⟩ := col_tri_pareto p t hT3
  have hmin : floorPay p t S k a ≤ min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false) :=
    min_le_min (hfac true) (hfac false)
  apply hmin.trans
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : min (x ^ 3 * (u : ℝ) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ m) ∈
        groupPairsValues m := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩, (u : ℝ), u.property, ?_⟩
      congr 1 <;> ring
    have hle := min_le_min
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 m))
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) m))
    calc
      min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false)
        ≤ min ((u : ℝ) ^ m * x ^ 3) ((1 - (u : ℝ)) ^ m * ((1 - x) ^ 2 * (1 + 2 * x))) := hle
      _ = min (x ^ 3 * (u : ℝ) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (1 - (u : ℝ)) ^ m) := by
          congr 1 <;> ring
      _ ≤ w := hw.2 hmem
  · have hmem : min (x ^ 3 * (1 - (u : ℝ)) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ m) ∈
        groupPairsValues m := by
      refine ⟨1 - x, ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩,
        1 - (u : ℝ), ⟨sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩, ?_⟩
      congr 1 <;> ring
    have hle := min_le_min
      (mul_le_mul_of_nonneg_left h1 (pow_nonneg u.property.1 m))
      (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr u.property.2) m))
    calc
      min ((u : ℝ) ^ m * col p t T true) ((1 - (u : ℝ)) ^ m * col p t T false)
        ≤ min ((u : ℝ) ^ m * ((1 - x) ^ 2 * (1 + 2 * x))) ((1 - (u : ℝ)) ^ m * x ^ 3) := hle
      _ = min (x ^ 3 * (1 - (u : ℝ)) ^ m) ((1 - x) ^ 2 * (1 + 2 * x) * (u : ℝ) ^ m) := by
          rw [min_comm]; congr 1 <;> ring
      _ ≤ w := hw.2 hmem

/-! ## 4. Main consequences for all odd n ≥ 5 and for 7 players -/

/-- Any surviving subset S of odd size 2m'+3 with floorPay > max groupPairsValues m
is Hall-free and has at least m'+4 live internal edges. -/
theorem odd_liveIn_ge_of_gt {n m m' k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 2 * m' + 3)
    (hm : m = (n - 3) / 2) {w : ℝ} (hw : IsGreatest (groupPairsValues m) w)
    (a : I) (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ m' + 4 ≤ (liveIn p S).card := by
  have hw_low : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ m ≤ w := hw.2 (seven_twenty_seven_mem m)
  have hh : HallFree p S := hall_free_of_ge ho (by omega) p t hs a (by rw [← hm]; exact hw_low.trans hgt.le)
  refine ⟨hh, ?_⟩
  by_contra! hlt
  have htm := (odd_sparse_classify p S hS hh (by omega)).2
  exact (tri_match_le_greatest p t hs hS hm htm a hw).not_gt hgt

/-- Closure of |S| ≤ 3 in SignedPair.Witness for every odd n ≥ 5 (reducing H1 to |S| = 5). -/
theorem witness_card_ge_five {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    5 ≤ S.card := by
  have hoddS : Odd S.card := by
    obtain ⟨m, rfl⟩ := ho
    exact ⟨m - k, by omega⟩
  by_contra! hlt
  obtain ⟨q, hq⟩ := hoddS
  have h13 : S.card = 1 ∨ S.card = 3 := by omega
  rcases h13 with h1 | h3
  · have hw_low : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ w :=
      hw.2 (seven_twenty_seven_mem ((n - 3) / 2))
    exact ((size_one_lt ho (by omega) p t hs h1 a).trans_le hw_low).not_gt hgt
  · have hcard : (liveIn p S).card ≤ 3 := by
      have hsub : (liveIn p S).image Subtype.val ⊆ S.powersetCard 2 := by
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hd).2, d.property⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_powersetCard, h3] at this
      exact this
    have hge := (odd_liveIn_ge_of_gt ho hn p t hs (m' := 0) (by omega) rfl hw a hgt).2
    omega

/-- Global minimum live-edge bound for every strict odd-n counterexample. -/
theorem odd_global_edges_ge {n : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < min (headPoly p t) (tailPoly p t)) :
    HallFree p Finset.univ ∧ (n - 3) / 2 + 4 ≤ (live p).card := by
  have hfp : floorPay p t Finset.univ 0 0 = min (headPoly p t) (tailPoly p t) := by
    simp [floorPay, col, unanimous, headPoly, tailPoly, avg, face]
  have hs : n = (Finset.univ : Finset (Fin n)).card + 2 * 0 := by simp
  have hS : (Finset.univ : Finset (Fin n)).card = 2 * ((n - 3) / 2) + 3 := by
    obtain ⟨m, rfl⟩ := ho; simp; omega
  have h := odd_liveIn_ge_of_gt ho hn p t hs hS rfl hw 0 (hfp.symm ▸ hgt)
  have heq : liveIn p Finset.univ = live p := by
    ext d; simp [liveIn]
  rwa [heq] at h

/-- Seven-player specialization: a minimal-live optimal counterexample has at least
6 live edges, is Hall-free, and any 5+2 strategy reaching value 7 must keep 5 to 10
live internal edges (so (live p).card ∈ [6, 11]) and stay Hall-free. -/
theorem seven_counter_edges_ge {p : Seven.Bias} {t : Seven.Tab} {w : ℝ}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 6 ≤ (live p).card := by
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hgt : wc < value 7 := by
    have hle : wc ≤ value 7 := Seven.seven_lower hwc.1
    refine hle.lt_of_ne ?_
    intro heq
    exact hnot (heq ▸ hwc)
  have hmin : wc < min (headPoly p t) (tailPoly p t) := by
    have hH : headPoly p t = value 7 := ht.balancedH
    have hT : tailPoly p t = value 7 := ht.balancedT
    rw [hH, hT, min_self]
    exact hgt
  exact odd_global_edges_ge (by decide) (by decide) p t hwc hmin

theorem seven_strict_sparse {p u : Seven.Bias} {t g : Seven.Tab} {w : ℝ} {d : Seven.Axis}
    (ht : Seven.Least p t (value 7) w) (a : I)
    (hbad : HasHallViolation u d.valᶜ ∨ (Seven.StrictPair.shared d u).card + 1 < (live p).card) :
    floorPay u g d.valᶜ 1 a < value 7 := by
  rcases hbad with hh | hsz
  · exact hall_lt_value (by decide) (by decide) u g
      (by rw [Seven.StrictPair.five d]) a hh
  · exact Seven.StrictPair.strict_size ht hsz g a

theorem seven_five_pair_window {p u : Seven.Bias} {t g : Seven.Tab} {w : ℝ} {d : Seven.Axis}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7))
    (a : I) (hge : value 7 ≤ floorPay u g d.valᶜ 1 a) :
    6 ≤ (live p).card ∧ (live p).card ≤ 11 ∧
    5 ≤ (Seven.StrictPair.shared d u).card ∧ (Seven.StrictPair.shared d u).card ≤ 10 ∧
    (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 ∧
    HallFree u d.valᶜ := by
  obtain ⟨_, hp6⟩ := seven_counter_edges_ge ht hnot
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hwc_lt : wc < floorPay u g d.valᶜ 1 a := by
    have hle : wc ≤ value 7 := Seven.seven_lower hwc.1
    exact (hle.lt_of_ne fun heq => hnot (heq ▸ hwc)).trans_le hge
  obtain ⟨hh, hlive5⟩ := odd_liveIn_ge_of_gt (n := 7) (m := 2) (m' := 1) (k := 1)
    (by decide) (by decide) u g (by rw [Seven.StrictPair.five d])
    (Seven.StrictPair.five d) rfl hwc a hwc_lt
  have hsh_eq : liveIn u d.valᶜ = Seven.StrictPair.shared d u := by
    ext e
    simp [liveIn, Seven.StrictPair.shared, Seven.internal, and_comm]
  rw [hsh_eq] at hlive5
  have hsh10 := Seven.StrictPair.ten d
  have hsh_le : (Seven.StrictPair.shared d u).card ≤ 10 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hsh10
  have hsz : (live p).card ≤ (Seven.StrictPair.shared d u).card + 1 := by
    by_contra! hlt
    exact (Seven.StrictPair.strict_size ht hlt g a).not_ge hge
  exact ⟨hp6, by omega, hlive5, hsh_le, hsz, hh⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.TriMatch
