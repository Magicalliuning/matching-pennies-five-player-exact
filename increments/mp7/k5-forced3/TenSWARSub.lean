import TenSWAR

/-! # Subset `K₃ + K₂` Higher-Dimensional Face Extension for `TenSWAR`

Generalizes `TenSWAR.checkFace` to `checkFaceSub`, allowing faces with `0 ≤ f.bnd.length ≤ 6`
pinned axes and subset dominance `H ⊆ H_{K₃+K₂}`, `T ⊆ T_{K₃+K₂}` over all unpinned axes
(automatically handling dummy axes and subset corners via monotonicity of `H T / (H + T)`).
Also provides `sparse9_direct_impossible` for direct `bound ≤ 9` proofs without edge gluing. -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARSub
open BinaryReduction (I)
open BinaryReduction.Rigidity
open Bundles.Masks (Idx ten Tuple read assemble upward mono_of_upward)
open DenseFive (Pattern decoded)
open TenSparse9 (Ord9Step checkOrd9 order9_sound sparse9 sparse9_contradiction sparse9_sound)
open TenSWARBase (vLoR vHiR vLoR_pos vLoR_lt_w w_lt_vHiR k3_k2_face_nonneg k3_k2_face_dual_nonneg
  affine_nonneg_of_endpoints)
open TenSWARCore
open TenSWARML
open TenSWAR

/-! ## 1. Subset Higher-Dimensional `K₃ + K₂` Face Checker -/

def allDistinctIdx : List Idx → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => x == y)) && allDistinctIdx xs

def checkFaceSub (H T : ℕ) (f : K3K2Face) : Bool :=
  let bndAxes := f.bnd.map Prod.fst
  allDistinctIdx bndAxes &&
  allDistinctIdx [f.p1, f.p2, f.p3, f.q] &&
  (List.range 1024).all fun z =>
    if !faceMatchesBnd f.bnd z then true
    else
      let b1 := z.testBit f.p1.val
      let b2 := z.testBit f.p2.val
      let b3 := z.testBit f.p3.val
      let bq := z.testBit f.q.val
      let cnt := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
      if !f.dual then
        (!H.testBit z || (b1 && b2 && b3 && bq)) &&
        (!T.testBit z || (!bq && (cnt ≤ 1)))
      else
        (!T.testBit z || (!b1 && !b2 && !b3 && !bq)) &&
        (!H.testBit z || (bq && (cnt ≥ 2)))

def checkSparse9Direct (U : Tuple) (P : Bundles.Masks.Proof) : Bool :=
  let H := assemble ten U.rows true
  let T := assemble ten U.rows false
  upward H && sparse9 P && Bundles.Masks.verify P H T

/-! ## 2. Soundness Proofs -/

noncomputable section

private lemma nodup_of_allDistinctIdx : ∀ (l : List Idx), allDistinctIdx l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinctIdx, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_allDistinctIdx xs h.2⟩

private lemma ht_mono {h t h' t' v : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hle : h ≤ h') (tle : t ≤ t')
    (href : h' * t' ≤ v * (h' + t')) : h * t ≤ v * (h + t) := by
  have hh' : 0 ≤ h' := hh.trans hle
  have ht' : 0 ≤ t' := ht.trans tle
  rcases eq_or_lt_of_le (add_nonneg hh' ht') with h0 | hpos
  · have : h = 0 := by linarith
    have : t = 0 := by linarith
    subst_vars; simp
  · have h1 : h' * (h * t) ≤ h' * (h * t') :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tle hh) hh'
    have h2 : t' * (h * t) ≤ t' * (h' * t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle ht) ht'
    have h3 : (h' + t') * (h * t) ≤ (h' * t') * (h + t) := by linarith
    have h4 : (h' * t') * (h + t) ≤ (v * (h' + t')) * (h + t) :=
      mul_le_mul_of_nonneg_right href (add_nonneg hh ht)
    have hmul : (h' + t') * (h * t) ≤ (h' + t') * (v * (h + t)) := by linarith
    exact le_of_mul_le_mul_left hmul hpos

private lemma maskAvg_nonneg {M : ℕ} {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    0 ≤ maskAvg 10 M u := by
  unfold maskAvg
  apply Finset.sum_nonneg; intro z _
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact B2n_nonneg 10 z hu

/-- Factoring sum over `Finset.range (2 ^ n)` of a product over bits `0..n-1`. -/
private lemma sum_prod_testBit (n : ℕ) (F : ℕ → Bool → ℝ) :
    ∑ z ∈ Finset.range (2 ^ n), ∏ k ∈ Finset.range n, F k (z.testBit k) =
      ∏ k ∈ Finset.range n, (F k false + F k true) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, Finset.prod_range_succ]
    have hlow : ∀ z ∈ Finset.range (2 ^ m),
        (∏ k ∈ Finset.range (m + 1), F k (z.testBit k)) =
          (∏ k ∈ Finset.range m, F k (z.testBit k)) * F m false := by
      intro z hz
      rw [Finset.prod_range_succ]
      have hbit : z.testBit m = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Finset.mem_range.mp hz)]
        rfl
      rw [hbit]
    have hhi : ∀ z ∈ Finset.range (2 ^ m),
        (∏ k ∈ Finset.range (m + 1), F k ((2 ^ m + z).testBit k)) =
          (∏ k ∈ Finset.range m, F k (z.testBit k)) * F m true := by
      intro z hz
      have hzm : z < 2 ^ m := Finset.mem_range.mp hz
      rw [Finset.prod_range_succ]
      have hbit_m : (2 ^ m + z).testBit m = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_of_dvd_right (dvd_refl (2 ^ m)),
            Nat.div_self (by positivity), Nat.div_eq_of_lt hzm]
        rfl
      rw [hbit_m]
      congr 1
      apply Finset.prod_congr rfl; intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hbit_k : (2 ^ m + z).testBit k = z.testBit k := by
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hkm
        obtain ⟨q, hq⟩ := hdvd
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hq' : 2 ^ m = 2 ^ k * (2 * q) := by rw [hq, pow_succ]; ring
        rw [hq', Nat.mul_add_div (by positivity : 0 < 2 ^ k),
            Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
        have : (2 * q + z / 2 ^ k) % 2 = (z / 2 ^ k) % 2 := by omega
        rw [this]
      rw [hbit_k]
    rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhi,
        ← Finset.sum_mul, ← Finset.sum_mul, ← mul_add, ih]

/-- Marginal expectation of a 4-bit cylinder over all `z < 1024`. -/
private lemma sum_B2n_four_bits (a b c d : Idx)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (va vb vc vd : Bool) (u : Fin 10 → ℝ) :
    ∑ z ∈ Finset.range 1024,
      (if z.testBit a.val = va ∧ z.testBit b.val = vb ∧ z.testBit c.val = vc ∧ z.testBit d.val = vd
        then (1 : ℝ) else 0) * B2n 10 z u =
      (if va then u a else 1 - u a) * (if vb then u b else 1 - u b) *
      (if vc then u c else 1 - u c) * (if vd then u d else 1 - u d) := by
  let F : ℕ → Bool → ℝ := fun k bit =>
    if hk : k < 10 then
      let ki : Idx := ⟨k, hk⟩
      let ok := (if ki = a then bit == va else true) &&
                (if ki = b then bit == vb else true) &&
                (if ki = c then bit == vc else true) &&
                (if ki = d then bit == vd else true)
      if ok then (if bit then u ki else 1 - u ki) else 0
    else 1
  have hterm : ∀ z < 1024,
      (if z.testBit a.val = va ∧ z.testBit b.val = vb ∧ z.testBit c.val = vc ∧ z.testBit d.val = vd
        then (1 : ℝ) else 0) * B2n 10 z u = ∏ k ∈ Finset.range 10, F k (z.testBit k) := by
    intro z _
    have hprod_fin : (∏ k ∈ Finset.range 10, F k (z.testBit k)) =
        ∏ k : Idx, F k.val (z.testBit k.val) := by
      symm
      exact Fin.prod_univ_eq_prod_range (fun k => F k (z.testBit k)) 10
    rw [hprod_fin]
    by_cases hc4 : z.testBit a.val = va ∧ z.testBit b.val = vb ∧ z.testBit c.val = vc ∧ z.testBit d.val = vd
    · rw [if_pos hc4, one_mul]; unfold B2n
      apply Finset.prod_congr rfl; intro k _
      dsimp only [F]; rw [dif_pos k.isLt]
      have hok : ((if k = a then z.testBit k.val == va else true) &&
                  (if k = b then z.testBit k.val == vb else true) &&
                  (if k = c then z.testBit k.val == vc else true) &&
                  (if k = d then z.testBit k.val == vd else true)) = true := by
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · split_ifs with h <;> [subst h; rfl]; exact beq_iff_eq.mpr hc4.1
        · split_ifs with h <;> [subst h; rfl]; exact beq_iff_eq.mpr hc4.2.1
        · split_ifs with h <;> [subst h; rfl]; exact beq_iff_eq.mpr hc4.2.2.1
        · split_ifs with h <;> [subst h; rfl]; exact beq_iff_eq.mpr hc4.2.2.2
      rw [if_pos hok]
    · rw [if_neg hc4, zero_mul]
      symm
      by_cases ha : z.testBit a.val = va
      · by_cases hb : z.testBit b.val = vb
        · by_cases hcc : z.testBit c.val = vc
          · have hd : z.testBit d.val ≠ vd := fun h => hc4 ⟨ha, hb, hcc, h⟩
            apply Finset.prod_eq_zero (Finset.mem_univ d)
            dsimp only [F]; simp [d.isLt, hd]
          · apply Finset.prod_eq_zero (Finset.mem_univ c)
            dsimp only [F]; simp [c.isLt, hcc]
        · apply Finset.prod_eq_zero (Finset.mem_univ b)
          dsimp only [F]; simp [b.isLt, hb]
      · apply Finset.prod_eq_zero (Finset.mem_univ a)
        dsimp only [F]; simp [a.isLt, ha]
  rw [Finset.sum_congr rfl fun z hz => hterm z (Finset.mem_range.mp hz)]
  have h1024 : (1024 : ℕ) = 2 ^ 10 := by decide
  rw [h1024, sum_prod_testBit 10 F]
  rw [← Fin.prod_univ_eq_prod_range (fun k => F k false + F k true) 10]
  have hfac : ∀ k : Idx, (F k.val false + F k.val true) =
      if k = a then (if va then u a else 1 - u a)
      else if k = b then (if vb then u b else 1 - u b)
      else if k = c then (if vc then u c else 1 - u c)
      else if k = d then (if vd then u d else 1 - u d)
      else 1 := by
    intro k
    dsimp only [F]; simp only [k.isLt, ↓reduceDIte]
    by_cases hka : k = a
    · subst hka; cases va <;> simp [hab, hac, had]
    · by_cases hkb : k = b
      · subst hkb; cases vb <;> simp [hab.symm, hbc, hbd]
      · by_cases hkc : k = c
        · subst hkc; cases vc <;> simp [hac.symm, hbc.symm, hcd]
        · by_cases hkd : k = d
          · subst hkd; cases vd <;> simp [had.symm, hbd.symm, hcd.symm]
          · simp [hka, hkb, hkc, hkd]
  rw [Finset.prod_congr rfl fun k _ => hfac k]
  have hS : ({a, b, c, d} : Finset Idx) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hS]
  · rw [Finset.prod_insert (by simp [hab, hac, had]),
        Finset.prod_insert (by simp [hbc, hbd]),
        Finset.prod_insert (by simp [hcd]),
        Finset.prod_singleton]
    simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

private lemma indicator_primal (b1 b2 b3 bq : Bool)
    (hq : bq = false)
    (hcnt : (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≤ 1) :
    (1 : ℝ) ≤
      (if b1 = false ∧ b2 = false ∧ b3 = false ∧ bq = false then (1 : ℝ) else 0) +
      (if b1 = true  ∧ b2 = false ∧ b3 = false ∧ bq = false then 1 else 0) +
      (if b1 = false ∧ b2 = true  ∧ b3 = false ∧ bq = false then 1 else 0) +
      (if b1 = false ∧ b2 = false ∧ b3 = true  ∧ bq = false then 1 else 0) := by
  subst hq
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

private lemma indicator_dual (b1 b2 b3 bq : Bool)
    (hq : bq = true)
    (hcnt : 2 ≤ (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)) :
    (1 : ℝ) ≤
      (if b1 = true  ∧ b2 = true  ∧ b3 = true  ∧ bq = true then (1 : ℝ) else 0) +
      (if b1 = false ∧ b2 = true  ∧ b3 = true  ∧ bq = true then 1 else 0) +
      (if b1 = true  ∧ b2 = false ∧ b3 = true  ∧ bq = true then 1 else 0) +
      (if b1 = true  ∧ b2 = true  ∧ b3 = false ∧ bq = true then 1 else 0) := by
  subst hq
  cases b1 <;> cases b2 <;> cases b3 <;> simp_all

private lemma ite_one_zero_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

private lemma maskAvg_eq_range1024 (M : ℕ) (u : Fin 10 → ℝ) :
    maskAvg 10 M u = ∑ z ∈ Finset.range 1024, (if M.testBit z then (1 : ℝ) else 0) * B2n 10 z u := rfl

theorem checkFaceSub_sound {H T : ℕ} {f : K3K2Face} {w : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hchk : checkFaceSub H T f = true)
    {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (hbnd : ∀ p ∈ f.bnd, u p.1 = if p.2 then 1 else 0) :
    maskAvg 10 H u * maskAvg 10 T u ≤ w * (maskAvg 10 H u + maskAvg 10 T u) := by
  unfold checkFaceSub at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨_, hfree_d⟩, hall⟩ := hchk
  have hfn : ([f.p1, f.p2, f.p3, f.q] : List Idx).Nodup := nodup_of_allDistinctIdx _ hfree_d
  have hp12 : f.p1 ≠ f.p2 := by simp at hfn; exact hfn.1.1
  have hp13 : f.p1 ≠ f.p3 := by simp at hfn; exact hfn.1.2.1
  have hp1q : f.p1 ≠ f.q  := by simp at hfn; exact hfn.1.2.2
  have hp23 : f.p2 ≠ f.p3 := by simp at hfn; exact hfn.2.1.1
  have hp2q : f.p2 ≠ f.q  := by simp at hfn; exact hfn.2.1.2
  have hp3q : f.p3 ≠ f.q  := by simp at hfn; exact hfn.2.2
  have hB_zero : ∀ z < 1024, faceMatchesBnd f.bnd z = false → B2n 10 z u = 0 := by
    intro z _ hfm
    unfold faceMatchesBnd at hfm
    rw [List.all_eq_false] at hfm
    obtain ⟨p, hp, hne⟩ := hfm
    have hne : z.testBit p.1.val ≠ p.2 := fun h => hne (beq_iff_eq.mpr h)
    unfold B2n
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    have hup := hbnd p hp
    cases hp2 : p.2 <;> cases hzb : z.testBit p.1.val
    · exfalso; exact hne (by rw [hp2, hzb])
    · rw [hp2] at hup; simp only [Bool.false_eq_true, ↓reduceIte] at hup; simp only [↓reduceIte, hup]
    · rw [hp2] at hup; simp only [↓reduceIte] at hup; rw [if_neg (by decide), hup]; ring
    · exfalso; exact hne (by rw [hp2, hzb])
  have hH0 := maskAvg_nonneg (M := H) hu
  have hT0 := maskAvg_nonneg (M := T) hu
  set x1 := u f.p1; set x2 := u f.p2; set x3 := u f.p3; set xq := u f.q
  cases hdual : f.dual
  · -- Primal case: H ⊆ {1111}, T ⊆ {!bq && cnt ≤ 1}
    set Href := x1 * x2 * x3 * xq
    set Tref := (1 - xq) * ((1 - x1) * (1 - x2) * (1 - x3) +
      x1 * (1 - x2) * (1 - x3) + (1 - x1) * x2 * (1 - x3) + (1 - x1) * (1 - x2) * x3)
    have hHle : maskAvg 10 H u ≤ Href := by
      have hsum := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q true true true true u
      simp only [↓reduceIte] at hsum
      rw [maskAvg_eq_range1024, show Href = _ from hsum.symm]
      apply Finset.sum_le_sum; intro z hz
      have hzn := Finset.mem_range.mp hz
      by_cases hfm : faceMatchesBnd f.bnd z = true
      · have hcz := hall z (List.mem_range.mpr hzn)
        simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdual, Bool.not_false,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcz
        by_cases hbit : H.testBit z = true
        · have hb := hcz.1.resolve_left (by simp [hbit])
          rw [if_pos hbit, if_pos ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩]
        · rw [if_neg hbit, zero_mul]
          exact mul_nonneg (ite_one_zero_nonneg _) (B2n_nonneg 10 z hu)
      · have hfm' : faceMatchesBnd f.bnd z = false := Bool.eq_false_iff.mpr hfm
        rw [hB_zero z hzn hfm', mul_zero, mul_zero]
    have hTle : maskAvg 10 T u ≤ Tref := by
      have s000 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q false false false false u
      have s100 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q true false false false u
      have s010 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q false true false false u
      have s001 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q false false true false u
      simp only [Bool.false_eq_true, ↓reduceIte] at s000 s100 s010 s001
      have hTref_eq : Tref = ∑ z ∈ Finset.range 1024,
          ((if z.testBit f.p1.val = false ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false then (1:ℝ) else 0) +
           (if z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false then 1 else 0) +
           (if z.testBit f.p1.val = false ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false then 1 else 0) +
           (if z.testBit f.p1.val = false ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = false then 1 else 0)) *
          B2n 10 z u := by
        simp only [add_mul, Finset.sum_add_distrib, s000, s100, s010, s001]
        dsimp only [Tref, x1, x2, x3, xq]; ring
      rw [maskAvg_eq_range1024, hTref_eq]
      apply Finset.sum_le_sum; intro z hz
      have hzn := Finset.mem_range.mp hz
      by_cases hfm : faceMatchesBnd f.bnd z = true
      · have hcz := hall z (List.mem_range.mpr hzn)
        simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdual, Bool.not_false,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcz
        by_cases hbit : T.testBit z = true
        · have hb := hcz.2.resolve_left (by simp [hbit])
          simp only [decide_eq_true_eq] at hb
          rw [if_pos hbit]
          exact mul_le_mul_of_nonneg_right
            (indicator_primal _ _ _ _ hb.1 hb.2) (B2n_nonneg 10 z hu)
        · rw [if_neg hbit, zero_mul]
          refine mul_nonneg ?_ (B2n_nonneg 10 z hu)
          linarith [ite_one_zero_nonneg (z.testBit f.p1.val = false ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false),
                    ite_one_zero_nonneg (z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false),
                    ite_one_zero_nonneg (z.testBit f.p1.val = false ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = false),
                    ite_one_zero_nonneg (z.testBit f.p1.val = false ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = false)]
      · have hfm' : faceMatchesBnd f.bnd z = false := Bool.eq_false_iff.mpr hfm
        rw [hB_zero z hzn hfm', mul_zero, mul_zero]
    have href_le : Href * Tref ≤ w * (Href + Tref) := by
      have hk := k3_k2_face_nonneg hw (hu f.p1) (hu f.p2) (hu f.p3) (hu f.q)
      dsimp only [Href, Tref, x1, x2, x3, xq]; linarith
    exact ht_mono hH0 hT0 hHle hTle href_le
  · -- Dual case: T ⊆ {0000}, H ⊆ {bq && cnt ≥ 2}
    set Tref := (1 - x1) * (1 - x2) * (1 - x3) * (1 - xq)
    set Href := xq * (x1 * x2 * x3 + (1 - x1) * x2 * x3 + x1 * (1 - x2) * x3 + x1 * x2 * (1 - x3))
    have hTle : maskAvg 10 T u ≤ Tref := by
      have hsum := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q false false false false u
      simp only [Bool.false_eq_true, ↓reduceIte] at hsum
      rw [maskAvg_eq_range1024, show Tref = _ from hsum.symm]
      apply Finset.sum_le_sum; intro z hz
      have hzn := Finset.mem_range.mp hz
      by_cases hfm : faceMatchesBnd f.bnd z = true
      · have hcz := hall z (List.mem_range.mpr hzn)
        simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdual,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcz
        by_cases hbit : T.testBit z = true
        · have hb := hcz.1.resolve_left (by simp [hbit])
          rw [if_pos hbit, if_pos ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩]
        · rw [if_neg hbit, zero_mul]
          exact mul_nonneg (ite_one_zero_nonneg _) (B2n_nonneg 10 z hu)
      · have hfm' : faceMatchesBnd f.bnd z = false := Bool.eq_false_iff.mpr hfm
        rw [hB_zero z hzn hfm', mul_zero, mul_zero]
    have hHle : maskAvg 10 H u ≤ Href := by
      have s111 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q true true true true u
      have s011 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q false true true true u
      have s101 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q true false true true u
      have s110 := sum_B2n_four_bits f.p1 f.p2 f.p3 f.q hp12 hp13 hp1q hp23 hp2q hp3q true true false true u
      simp only [Bool.false_eq_true, ↓reduceIte] at s111 s011 s101 s110
      have hHref_eq : Href = ∑ z ∈ Finset.range 1024,
          ((if z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true then (1:ℝ) else 0) +
           (if z.testBit f.p1.val = false ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true then 1 else 0) +
           (if z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true then 1 else 0) +
           (if z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = true then 1 else 0)) *
          B2n 10 z u := by
        simp only [add_mul, Finset.sum_add_distrib, s111, s011, s101, s110]
        dsimp only [Href, x1, x2, x3, xq]; ring
      rw [maskAvg_eq_range1024, hHref_eq]
      apply Finset.sum_le_sum; intro z hz
      have hzn := Finset.mem_range.mp hz
      by_cases hfm : faceMatchesBnd f.bnd z = true
      · have hcz := hall z (List.mem_range.mpr hzn)
        simp only [hfm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdual,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcz
        by_cases hbit : H.testBit z = true
        · have hb := hcz.2.resolve_left (by simp [hbit])
          simp only [decide_eq_true_eq] at hb
          rw [if_pos hbit]
          exact mul_le_mul_of_nonneg_right
            (indicator_dual _ _ _ _ hb.1 hb.2) (B2n_nonneg 10 z hu)
        · rw [if_neg hbit, zero_mul]
          refine mul_nonneg ?_ (B2n_nonneg 10 z hu)
          linarith [ite_one_zero_nonneg (z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true),
                    ite_one_zero_nonneg (z.testBit f.p1.val = false ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true),
                    ite_one_zero_nonneg (z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = false ∧ z.testBit f.p3.val = true  ∧ z.testBit f.q.val = true),
                    ite_one_zero_nonneg (z.testBit f.p1.val = true  ∧ z.testBit f.p2.val = true  ∧ z.testBit f.p3.val = false ∧ z.testBit f.q.val = true)]
      · have hfm' : faceMatchesBnd f.bnd z = false := Bool.eq_false_iff.mpr hfm
        rw [hB_zero z hzn hfm', mul_zero, mul_zero]
    have href_le : Href * Tref ≤ w * (Href + Tref) := by
      have hk := k3_k2_face_dual_nonneg hw (hu f.p1) (hu f.p2) (hu f.p3) (hu f.q)
      dsimp only [Href, Tref, x1, x2, x3, xq]; linarith
    exact ht_mono hH0 hT0 hHle hTle href_le

private lemma checkFaceSub_bnd_nodup {H T : ℕ} {f : K3K2Face} (hf : checkFaceSub H T f = true) :
    (f.bnd.reverse.map Prod.fst).Nodup := by
  unfold checkFaceSub at hf
  simp only [Bool.and_eq_true] at hf
  rw [List.map_reverse, List.nodup_reverse]
  exact nodup_of_allDistinctIdx _ hf.1.1

lemma leafTan_sub_sound {H T : ℕ} {w : ℝ} {B : DBox} {depth P Hml Tml : ℕ}
    {cP cH cT : ℕ → ℝ} {f : K3K2Face} {masks : List ℕ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hlo : Vlo < w) (hhi : w < Vhi)
    (hfchk : checkFaceSub H T f = true)
    (hv : BoxValid B)
    (hPzero : ∀ i ≥ N3, lane P i = 0) (hPbound : ∀ i, lane P i ≤ SCALE)
    (hHzero : ∀ z ≥ N2, lane Hml z = 0) (hHbound : ∀ z, lane Hml z ≤ SCALE)
    (hTzero : ∀ z ≥ N2, lane Tml z = 0) (hTbound : ∀ z, lane Tml z ≤ SCALE)
    (hPapp : ∀ i < N3, cP i ≤ (lane P i : ℝ) ∧ (lane P i : ℝ) ≤ cP i + (depth : ℝ))
    (hHapp : ∀ z < N2, cH z ≤ (lane Hml z : ℝ) ∧ (lane Hml z : ℝ) ≤ cH z + (depth : ℝ))
    (hTapp : ∀ z < N2, cT z ≤ (lane Tml z : ℝ) ∧ (lane Tml z : ℝ) ≤ cT z + (depth : ℝ))
    (hPev : ∀ u : Fin 10 → ℝ, evalReal cP u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u))
    (hHev : ∀ u : Fin 10 → ℝ, evalMLReal cH u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u))
    (hTev : ∀ u : Fin 10 → ℝ, evalMLReal cT u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B u))
    (hchk : leafTanCheck B depth P Hml Tml f masks = true)
    {u : Fin 10 → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) ≤
      w * (maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) := by
  unfold leafTanCheck at hchk
  set err := depth + depth / 7 + 66
  set n := f.bnd.length
  dsimp only at hchk
  split at hchk
  · cases hchk
  · next hbad =>
    simp only [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, not_or] at hbad
    have hface : boxOnFace B f.bnd = true := Bool.eq_true_of_not_eq_false hbad.1.1
    have herr_lt : err < 2 ^ 25 := by have := hbad.1.2; simp [Nat.shiftLeft_eq] at this; omega
    have hHT_ltW : ∀ z, lane Hml z + lane Tml z < 2 ^ W := fun z => by
      have := hHbound z; have := hTbound z; rw [SCALE_eq] at *; rw [two_pow_W_eq]; omega
    have hHT_lane : ∀ z, lane (Hml + Tml) z = lane Hml z + lane Tml z := lane_add_of_bound hHT_ltW
    have hHT_zero : ∀ z ≥ 2 ^ 10, lane (Hml + Tml) z = 0 := fun z hz => by
      rw [hHT_lane, hHzero z (by simpa [N2] using hz), hTzero z (by simpa [N2] using hz)]
    have hHT_bound : ∀ z, lane (Hml + Tml) z ≤ 2 ^ 27 := fun z => by
      rw [hHT_lane]; have := hHbound z; have := hTbound z; rw [SCALE_eq] at *; omega
    have hHT_app : ∀ z < 2 ^ 10, (cH z + cT z) ≤ (lane (Hml + Tml) z : ℝ) ∧
        (lane (Hml + Tml) z : ℝ) ≤ (cH z + cT z) + (2 * (depth : ℝ)) := fun z hz => by
      have hzN : z < N2 := by simpa [N2] using hz
      have h1 := hHapp z hzN; have h2 := hTapp z hzN
      rw [hHT_lane, Nat.cast_add]; constructor <;> linarith
    set S3 := lift3 (Hml + Tml)
    have hL3 := lift3Aux_sound 10 (le_refl 10) (Hml + Tml) (fun z => cH z + cT z) (2 * (depth : ℝ))
      (by positivity) hHT_zero hHT_bound hHT_app
    have hS3_bound : ∀ i, lane S3 i ≤ 2 ^ 27 := hL3.2.1
    have hS3_app : ∀ i < N3, exactLift3 (fun z => cH z + cT z) i ≤ (lane S3 i : ℝ) ∧
        (lane S3 i : ℝ) ≤ exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + 10) := fun i hi => by
      have h := hL3.2.2 i hi
      change exactLift3 (fun z => cH z + cT z) i ≤ (lane S3 i : ℝ) ∧
        (lane S3 i : ℝ) ≤ exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + (10 : ℕ)) at h
      simpa using h
    have hnd := checkFaceSub_bnd_nodup hfchk
    have hrun : ∀ (v4 : ℕ) (hv4 : v4 ≤ 7) (ms : List ℕ),
        tanLoop err f.bnd.reverse ms ((ALL_BIAS + mulVFloor v4 S3) - P) = true →
        let vR : ℝ := ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ)
        let eV : ℕ → ℝ := fun i => vR * exactLift3 (fun z => cH z + cT z) i - cP i
        evalReal eV (applyBnd f.bnd.reverse u) ≤ evalReal eV u := by
      intro v4 hv4 ms hloop vR eV
      have hmv := mulVFloor_sound hv4 hS3_bound
      have hbias : ∀ i, lane ALL_BIAS i = if i < N3 then BIAS else 0 :=
        lane_buildAll (by unfold BIAS; rw [two_pow_W_eq]; decide)
      have hadd_ltW : ∀ i, lane ALL_BIAS i + lane (mulVFloor v4 S3) i < 2 ^ W := fun i => by
        rw [hbias]; have := hmv.2.1 i; split_ifs
        · unfold BIAS; rw [two_pow_W_eq]; omega
        · rw [two_pow_W_eq]; omega
      have hadd_lane : ∀ i, lane (ALL_BIAS + mulVFloor v4 S3) i =
          if i < N3 then BIAS + lane (mulVFloor v4 S3) i else 0 := fun i => by
        rw [lane_add_of_bound hadd_ltW, hbias]
        by_cases hi : i < N3
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi, hmv.1 i (by omega)]
      have hB_sub := (lane_sub_of_le_aux N3 (ALL_BIAS + mulVFloor v4 S3) P
        (fun i hi => by rw [hadd_lane, if_neg (by omega)])
        hPzero
        (fun i => by
          rw [hadd_lane]; by_cases hi : i < N3
          · rw [if_pos hi]; have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
          · rw [if_neg hi, hPzero i (by omega)])).2
      have hB_lane : ∀ i, lane ((ALL_BIAS + mulVFloor v4 S3) - P) i =
          if i < N3 then BIAS + lane (mulVFloor v4 S3) i - lane P i else 0 := fun i => by
        rw [hB_sub i, hadd_lane]
        by_cases hi : i < N3
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi, hPzero i (by omega)]
      have hBz : ∀ i ≥ N3, lane ((ALL_BIAS + mulVFloor v4 S3) - P) i = 0 := fun i hi => by
        rw [hB_lane, if_neg (by omega)]
      have hBr : ∀ i < N3, 3 * 2 ^ 26 ≤ lane ((ALL_BIAS + mulVFloor v4 S3) - P) i ∧
          lane ((ALL_BIAS + mulVFloor v4 S3) - P) i ≤ 2 ^ 28 + 10000000 := fun i hi => by
        rw [hB_lane, if_pos hi]
        have := hPbound i; have := hmv.2.1 i; rw [SCALE_eq] at *; unfold BIAS; omega
      have hvR_nn : 0 ≤ vR := by dsimp only [vR]; positivity
      have hvR_lt : vR ≤ 1 / 14 := by
        dsimp only [vR]
        have h1 : (1166832 + v4 : ℕ) ≤ 1166839 := by omega
        have h2 : ((1166832 + v4 : ℕ) : ℝ) ≤ 1166839 := by exact_mod_cast h1
        linarith
      have hBa : ∀ i < N3, eV i - ((depth : ℝ) + 64) ≤
          (lane ((ALL_BIAS + mulVFloor v4 S3) - P) i : ℝ) - (BIAS : ℝ) ∧
          (lane ((ALL_BIAS + mulVFloor v4 S3) - P) i : ℝ) - (BIAS : ℝ) ≤
          eV i + (((depth / 7 : ℕ) : ℝ) + 2) := by
        intro i hi
        rw [hB_lane, if_pos hi]
        have hleP : lane P i ≤ BIAS + lane (mulVFloor v4 S3) i := by
          have := hPbound i; rw [SCALE_eq] at *; unfold BIAS; omega
        rw [Nat.cast_sub hleP, Nat.cast_add]
        have hmv_i := hmv.2.2 i hi; dsimp only at hmv_i; dsimp only [vR] at *
        have hS_i := hS3_app i hi
        have hP_i := hPapp i hi
        have hdiv7 : (depth : ℝ) ≤ 7 * ((depth / 7 : ℕ) : ℝ) + 6 := by
          have : depth ≤ 7 * (depth / 7) + 6 := by omega
          exact_mod_cast this
        have hve : vR * (2 * (depth : ℝ) + 10) ≤ ((depth / 7 : ℕ) : ℝ) + 2 := by
          have h1 : vR * (2 * (depth : ℝ) + 10) ≤ (1 / 14) * (2 * (depth : ℝ) + 10) :=
            mul_le_mul_of_nonneg_right hvR_lt (by positivity)
          linarith
        dsimp only [eV, vR] at hve ⊢
        constructor
        · have : ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * exactLift3 (fun z => cH z + cT z) i ≤
              ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (lane S3 i : ℝ) :=
            mul_le_mul_of_nonneg_left hS_i.1 hvR_nn
          linarith
        · have : ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (lane S3 i : ℝ) ≤
              ((1166832 + v4 : ℕ) : ℝ) / (2 ^ 24 : ℝ) * (exactLift3 (fun z => cH z + cT z) i + (2 * (depth : ℝ) + 10)) :=
            mul_le_mul_of_nonneg_left hS_i.2 hvR_nn
          linarith
      have hsum_err : ((depth : ℝ) + 64) + (((depth / 7 : ℕ) : ℝ) + 2) ≤ (err : ℝ) := by
        dsimp only [err]; push_cast; linarith
      exact tanLoop_sound err f.bnd.reverse ms _ eV ((depth : ℝ) + 64) (((depth / 7 : ℕ) : ℝ) + 2)
        hnd hBz hBr hBa hsum_err herr_lt hloop u hu
    set u_bnd := applyBnd f.bnd.reverse u
    have heval_e : ∀ (v : ℝ) (x : Fin 10 → ℝ),
        evalReal (fun i => v * exactLift3 (fun z => cH z + cT z) i - cP i) x =
          (SCALE : ℝ) * (v * (maskAvg 10 H (boxPoint B x) + maskAvg 10 T (boxPoint B x)) -
            maskAvg 10 H (boxPoint B x) * maskAvg 10 T (boxPoint B x)) := by
      intro v x
      rw [evalReal_sub, evalReal_scale, evalReal_exactLift3, evalMLReal_add, hHev x, hTev x, hPev x]
      ring
    have h5 := hrun 5 (by decide) (masks.take n) hchk.1
    have h7 := hrun 7 (by decide) (masks.drop n) hchk.2
    have hv5 : (((1166832 + 5 : ℕ) : ℝ) / (2 ^ 24 : ℝ)) = vLoR := by unfold vLoR; norm_num
    have hv7 : (((1166832 + 7 : ℕ) : ℝ) / (2 ^ 24 : ℝ)) = vHiR := by unfold vHiR; norm_num
    dsimp only at h5 h7
    rw [heval_e, heval_e, hv5] at h5
    rw [heval_e, heval_e, hv7] at h7
    have hSpos : (0 : ℝ) < (SCALE : ℝ) := by rw [SCALE_eq]; norm_num
    have hdiff5 : 0 ≤ vLoR * ((maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) -
        (maskAvg 10 H (boxPoint B u_bnd) + maskAvg 10 T (boxPoint B u_bnd))) -
        (maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) -
         maskAvg 10 H (boxPoint B u_bnd) * maskAvg 10 T (boxPoint B u_bnd)) := by
      nlinarith
    have hdiff7 : 0 ≤ vHiR * ((maskAvg 10 H (boxPoint B u) + maskAvg 10 T (boxPoint B u)) -
        (maskAvg 10 H (boxPoint B u_bnd) + maskAvg 10 T (boxPoint B u_bnd))) -
        (maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u) -
         maskAvg 10 H (boxPoint B u_bnd) * maskAvg 10 T (boxPoint B u_bnd)) := by
      nlinarith
    have hdiff_w := affine_nonneg_of_endpoints (vLoR_lt_w hlo).le (w_lt_vHiR hhi).le hdiff5 hdiff7
    have hu_bnd_unit : ∀ j, 0 ≤ u_bnd j ∧ u_bnd j ≤ 1 := applyBnd_unit f.bnd.reverse hu
    have hq_bnd_unit : ∀ j, 0 ≤ boxPoint B u_bnd j ∧ boxPoint B u_bnd j ≤ 1 :=
      boxPoint_unit hv hu_bnd_unit
    have hu_bnd_face : ∀ p ∈ f.bnd, u_bnd p.1 = if p.2 then 1 else 0 := fun p hp =>
      applyBnd_mem f.bnd.reverse hnd u p (List.mem_reverse.mpr hp)
    have hq_bnd_face : ∀ p ∈ f.bnd, boxPoint B u_bnd p.1 = if p.2 then 1 else 0 :=
      boxPoint_onFace hface hu_bnd_face
    have hface_le := checkFaceSub_sound hw hfchk hq_bnd_unit hq_bnd_face
    linarith

lemma checkTree_sub_sound {H T : ℕ} {w : ℝ} (ords : List (Idx × Idx)) (faces : List K3K2Face)
    (hw : IsGreatest (groupPairsValues 2) w) (hlo : Vlo < w) (hhi : w < Vhi)
    (hfaces : faces.all (checkFaceSub H T) = true)
    (q : Fin 10 → ℝ) (hords : ∀ p ∈ ords, q p.1 ≤ q p.2) :
    ∀ (tr : SWARTree) (B : DBox) (depth P Hml Tml : ℕ) (cP cH cT : ℕ → ℝ),
      BoxValid B → InBox B q →
      (∀ i ≥ N3, lane P i = 0) → (∀ i, lane P i ≤ SCALE) →
      (∀ z ≥ N2, lane Hml z = 0) → (∀ z, lane Hml z ≤ SCALE) →
      (∀ z ≥ N2, lane Tml z = 0) → (∀ z, lane Tml z ≤ SCALE) →
      (∀ i < N3, cP i ≤ (lane P i : ℝ) ∧ (lane P i : ℝ) ≤ cP i + (depth : ℝ)) →
      (∀ z < N2, cH z ≤ (lane Hml z : ℝ) ∧ (lane Hml z : ℝ) ≤ cH z + (depth : ℝ)) →
      (∀ z < N2, cT z ≤ (lane Tml z : ℝ) ∧ (lane Tml z : ℝ) ≤ cT z + (depth : ℝ)) →
      (∀ u : Fin 10 → ℝ, evalReal cP u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u) * maskAvg 10 T (boxPoint B u)) →
      (∀ u : Fin 10 → ℝ, evalMLReal cH u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B u)) →
      (∀ u : Fin 10 → ℝ, evalMLReal cT u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B u)) →
      checkTree ords faces B depth P Hml Tml tr = true →
      maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q) := by
  intro tr
  induction tr with
  | pruneOrd u l =>
    intro B _ _ _ _ _ _ _ hv hq _ _ _ _ _ _ _ _ _ _ _ _ hchk
    simp only [checkTree, Bool.and_eq_true, hasOrd, List.any_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨p, hp, rfl, rfl⟩, hdead⟩ := hchk
    exact (ordDead_sound hv hq hdead (hords p hp)).elim
  | leafLin uNum =>
    intro B _ _ Hml Tml _ cH cT hv hq _ _ _ hHb _ hTb _ hHapp hTapp _ hHev hTev hchk
    have hu := localCoord_unit hq
    have hq_eq := boxPoint_localCoord B q
    have hq_unit : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := by rw [← hq_eq]; exact boxPoint_unit hv hu
    have hH_le : (SCALE : ℝ) * maskAvg 10 H q ≤ evalML Hml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hHev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hHapp z hz).1
    have hT_le : (SCALE : ℝ) * maskAvg 10 T q ≤ evalML Tml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hTev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hTapp z hz).1
    have hH0 := maskAvg_nonneg (M := H) hq_unit
    have hT0 := maskAvg_nonneg (M := T) hq_unit
    have h1 := leafLin_sound hu hH0 hT0 hHb hTb hH_le hT_le hchk
    have hw_gt := vLoR_lt_w hlo
    nlinarith
  | leafHT m swap sm =>
    intro B _ P Hml Tml cP cH cT hv hq hPz hPb _ hHb _ hTb hPapp hHapp hTapp hPev hHev hTev hchk
    have hu := localCoord_unit hq
    have hq_eq := boxPoint_localCoord B q
    have hq_unit : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := by rw [← hq_eq]; exact boxPoint_unit hv hu
    have hHT_le : (SCALE : ℝ) * (maskAvg 10 H q * maskAvg 10 T q) ≤ evalP P (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← mul_assoc, ← hPev (localCoord B q)]
      exact evalReal_mono hu fun i hi => (hPapp i hi).1
    have hH_le : (SCALE : ℝ) * maskAvg 10 H q ≤ evalML Hml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hHev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hHapp z hz).1
    have hT_le : (SCALE : ℝ) * maskAvg 10 T q ≤ evalML Tml (localCoord B q) := by
      conv_lhs => rw [← hq_eq]
      rw [← hTev (localCoord B q)]
      exact evalMLReal_mono hu fun z hz => (hTapp z hz).1
    have hH0 := maskAvg_nonneg (M := H) hq_unit
    have hT0 := maskAvg_nonneg (M := T) hq_unit
    have h1 := leafHT_sound hu hH0 hT0 hPz hPb hHb hTb hHT_le hH_le hT_le hchk
    have hw_gt := vLoR_lt_w hlo
    nlinarith
  | leafTan fi masks =>
    intro B depth P Hml Tml cP cH cT hv hq hPz hPb hHz hHb hTz hTb hPapp hHapp hTapp hPev hHev hTev hchk
    simp only [checkTree] at hchk
    cases hget : faces[fi]? with
    | none => simp [hget] at hchk
    | some f =>
      rw [hget] at hchk
      have hfmem : f ∈ faces := List.mem_of_getElem? hget
      have hfchk : checkFaceSub H T f = true := List.all_eq_true.mp hfaces f hfmem
      have hu := localCoord_unit hq
      have hres := leafTan_sub_sound hw hlo hhi hfchk hv hPz hPb hHz hHb hTz hTb
        hPapp hHapp hTapp hPev hHev hTev hchk hu
      rwa [boxPoint_localCoord B q] at hres
  | split k left right ihL ihR =>
    intro B depth P Hml Tml cP cH cT hv hq hPz hPb hHz hHb hTz hTb hPapp hHapp hTapp hPev hHev hTev hchk
    have hsplit : checkTree ords faces B depth P Hml Tml (.split k left right) =
        (checkChild ords faces B depth P Hml Tml k false left &&
         checkChild ords faces B depth P Hml Tml k true right) := by
      cases left <;> cases right <;> rfl
    rw [hsplit, Bool.and_eq_true] at hchk
    have hstep_child : ∀ (dir : Bool) (child : SWARTree),
        (∀ (B' : DBox) (depth' P' Hml' Tml' : ℕ) (cP' cH' cT' : ℕ → ℝ),
          BoxValid B' → InBox B' q →
          (∀ i ≥ N3, lane P' i = 0) → (∀ i, lane P' i ≤ SCALE) →
          (∀ z ≥ N2, lane Hml' z = 0) → (∀ z, lane Hml' z ≤ SCALE) →
          (∀ z ≥ N2, lane Tml' z = 0) → (∀ z, lane Tml' z ≤ SCALE) →
          (∀ i < N3, cP' i ≤ (lane P' i : ℝ) ∧ (lane P' i : ℝ) ≤ cP' i + (depth' : ℝ)) →
          (∀ z < N2, cH' z ≤ (lane Hml' z : ℝ) ∧ (lane Hml' z : ℝ) ≤ cH' z + (depth' : ℝ)) →
          (∀ z < N2, cT' z ≤ (lane Tml' z : ℝ) ∧ (lane Tml' z : ℝ) ≤ cT' z + (depth' : ℝ)) →
          (∀ u : Fin 10 → ℝ, evalReal cP' u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B' u) * maskAvg 10 T (boxPoint B' u)) →
          (∀ u : Fin 10 → ℝ, evalMLReal cH' u = (SCALE : ℝ) * maskAvg 10 H (boxPoint B' u)) →
          (∀ u : Fin 10 → ℝ, evalMLReal cT' u = (SCALE : ℝ) * maskAvg 10 T (boxPoint B' u)) →
          checkTree ords faces B' depth' P' Hml' Tml' child = true →
          maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q)) →
        InBox (boxHalf B k dir) q →
        checkChild ords faces B depth P Hml Tml k dir child = true →
        maskAvg 10 H q * maskAvg 10 T q ≤ w * (maskAvg 10 H q + maskAvg 10 T q) := by
      intro dir child ihC hq' hc
      have hv' := boxHalf_valid hv k dir
      have hP_sp := splitHalf_sound k dir hPb
      have hH_sp := splitML_sound k dir hHb
      have hT_sp := splitML_sound k dir hTb
      have hcast : ((depth + 1 : ℕ) : ℝ) = (depth : ℝ) + 1 := by push_cast; ring
      have hcheck_eq : checkTree ords faces (boxHalf B k dir) (depth + 1)
          (splitHalf (getAx k.val) dir P) (splitML (getAx2 k.val) dir Hml) (splitML (getAx2 k.val) dir Tml) child = true := by
        cases child <;> exact hc
      exact ihC (boxHalf B k dir) (depth + 1)
        (splitHalf (getAx k.val) dir P) (splitML (getAx2 k.val) dir Hml) (splitML (getAx2 k.val) dir Tml)
        (exactSplit k dir cP) (exactSplitML k dir cH) (exactSplitML k dir cT)
        hv' hq' hP_sp.1 hP_sp.2.1 hH_sp.1 hH_sp.2.1 hT_sp.1 hT_sp.2.1
        (fun i hi => by rw [hcast]; exact splitHalf_exact_lanes k dir hPb hPapp i hi)
        (fun z hz => by rw [hcast]; exact splitML_exact_lanes k dir hHb hHapp z hz)
        (fun z hz => by rw [hcast]; exact splitML_exact_lanes k dir hTb hTapp z hz)
        (fun u => by rw [evalReal_exactSplit, hPev, boxPoint_half])
        (fun u => by rw [evalMLReal_exactSplitML, hHev, boxPoint_half])
        (fun u => by rw [evalMLReal_exactSplitML, hTev, boxPoint_half])
        hcheck_eq
    rcases boxHalf_split hv hq k with ⟨hqL, _⟩ | ⟨hqR, _⟩
    · exact hstep_child false left ihL hqL hchk.1
    · exact hstep_child true right ihR hqR hchk.2

theorem swar_sub_bound {H T : ℕ} {w : ℝ} {ords : List (Idx × Idx)} {faces : List K3K2Face}
    {tr : SWARTree}
    (hw : IsGreatest (groupPairsValues 2) w) (hlo : Vlo < w) (hhi : w < Vhi)
    (hfaces : faces.all (checkFaceSub H T) = true)
    (hchk : checkSWAR H T ords faces tr = true)
    (q : Idx → I)
    (hords : ∀ p ∈ ords, (q p.1 : ℝ) ≤ (q p.2 : ℝ)) :
    Bundles.avg q (Bundles.ind ∘ read H) * Bundles.avg q (Bundles.ind ∘ read T) ≤
      w * (Bundles.avg q (Bundles.ind ∘ read H) + Bundles.avg q (Bundles.ind ∘ read T)) := by
  let qR : Fin 10 → ℝ := fun k => (q k : ℝ)
  have hrootV : BoxValid rootBox := fun _ => by unfold rootBox; decide
  have hrootIn : InBox rootBox qR := fun k => by
    unfold loBox hiBox rootBox; simp [qR, (q k).property.1, (q k).property.2]
  obtain ⟨hz, hb, _, hev⟩ := mulMask_sound 10 (le_refl 10) H T
  have hres := checkTree_sub_sound ords faces hw hlo hhi hfaces qR hords tr rootBox 0
    (mulMask 10 H T) (initML H) (initML T)
    (fun i => (lane (mulMask 10 H T) i : ℝ))
    (fun z => (lane (initML H) z : ℝ))
    (fun z => (lane (initML T) z : ℝ))
    hrootV hrootIn hz hb
    (fun z hz => lane_initML_zero H hz) (lane_initML_le H)
    (fun z hz => lane_initML_zero T hz) (lane_initML_le T)
    (fun i _ => ⟨le_refl _, by simp⟩)
    (fun z _ => ⟨le_refl _, by simp⟩)
    (fun z _ => ⟨le_refl _, by simp⟩)
    (fun u => by rw [boxPoint_root, ← evalP_eq_evalReal, evalP_eq_evalPn, hev u])
    (fun u => by rw [boxPoint_root]; exact evalML_initML H u)
    (fun u => by rw [boxPoint_root]; exact evalML_initML T u)
    hchk
  rwa [maskAvg_eq_avg H q, maskAvg_eq_avg T q] at hres

private lemma min_le_of_mul_le {a H T w : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hw : 0 ≤ w)
    (h : H * T ≤ w * (H + T)) : min (a * H) ((1 - a) * T) ≤ w := by
  rcases eq_or_lt_of_le (add_nonneg hH hT) with hzero | hpos
  · have hH0 : H = 0 := by linarith
    have hT0 : T = 0 := by linarith
    rw [hH0, hT0]; simp [hw]
  · set m := min (a * H) ((1 - a) * T)
    have h1 : m * T ≤ a * H * T := by nlinarith [min_le_left (a * H) ((1 - a) * T)]
    have h2 : m * H ≤ (1 - a) * T * H := by nlinarith [min_le_right (a * H) ((1 - a) * T)]
    have h3 : m * (H + T) ≤ w * (H + T) := by linarith
    exact le_of_mul_le_mul_right h3 hpos

theorem swar_sub_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {U : Tuple}
    {symOrds : List (Idx × Idx)} {ord9Steps : List Ord9Step}
    {faces : List K3K2Face} {tr : SWARTree}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten U)
    (hdom : ∀ q : Idx → I, ∃ q' : Idx → I,
      Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)) =
        Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows true)) ∧
      Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false)) =
        Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows false)) ∧
      ∀ s ∈ symOrds, (q' s.1 : ℝ) ≤ q' s.2)
    (hord9 : ord9Steps.all (checkOrd9 U) = true)
    (hfaces : faces.all (checkFaceSub (assemble ten U.rows true) (assemble ten U.rows false)) = true)
    (htree : checkSWAR (assemble ten U.rows true) (assemble ten U.rows false)
      (symOrds ++ ord9Steps.map fun s => (s.u, s.l)) faces tr = true) :
    False := by
  obtain ⟨v, hv, hlo, hhi⟩ := threshold_interval
  have hv_lt : v < value 7 := (seven_lower hv.1).lt_of_ne fun heq => hn (heq ▸ hv)
  obtain ⟨q, a, hpay0⟩ := DenseFive.pay (decoded ht hr) hp
  rw [ht.balancedH, ht.balancedT, min_self] at hpay0
  obtain ⟨q', hH_eq, hT_eq, hsym⟩ := hdom q
  have hpay : value 7 ≤ min ((a : ℝ) * Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)))
      ((1 - (a : ℝ)) * Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false))) := by
    rwa [hH_eq, hT_eq]
  have hords : ∀ s ∈ symOrds ++ ord9Steps.map (fun s => (s.u, s.l)), (q' s.1 : ℝ) ≤ q' s.2 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hsym s h1
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp h2
      exact order9_sound ht hn h11 hpay (List.all_eq_true.mp hord9 st hst)
  have hmul := swar_sub_bound hv hlo hhi hfaces htree q' hords
  have hq'_unit : ∀ j, 0 ≤ (q' j : ℝ) ∧ (q' j : ℝ) ≤ 1 := fun j => (q' j).property
  have hH0 : 0 ≤ Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows true)) := by
    rw [← maskAvg_eq_avg]; exact maskAvg_nonneg hq'_unit
  have hT0 : 0 ≤ Bundles.avg q' (Bundles.ind ∘ read (assemble ten U.rows false)) := by
    rw [← maskAvg_eq_avg]; exact maskAvg_nonneg hq'_unit
  have hv0 : 0 ≤ v := (vLoR_pos.trans (vLoR_lt_w hlo)).le
  have hmin := min_le_of_mul_le (a := (a : ℝ)) hH0 hT0 hv0 hmul
  linarith

theorem sparse9_direct_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {U : Tuple}
    {P : Bundles.Masks.Proof}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    (hp : Pattern p t r ten U)
    (hok : checkSparse9Direct U P = true) : False := by
  simp only [checkSparse9Direct, Bool.and_eq_true] at hok
  obtain ⟨⟨hup, hsp⟩, hver⟩ := hok
  obtain ⟨q, a, hpay⟩ := DenseFive.pay (decoded ht hr) hp
  rw [ht.balancedH, ht.balancedT, min_self] at hpay
  obtain ⟨q5, u5, hq9, hH5, hT5⟩ := sparse9_sound hsp hver (mono_of_upward hup) q
  have hpay5 : value 7 ≤ min ((a : ℝ) * SignedPair.col q5 u5 Finset.univ true)
      ((1 - (a : ℝ)) * SignedPair.col q5 u5 Finset.univ false) :=
    hpay.trans (min_le_min (mul_le_mul_of_nonneg_left hH5 a.property.1)
      (mul_le_mul_of_nonneg_left hT5 (sub_nonneg.mpr a.property.2)))
  exact sparse9_contradiction ht hn h11 hq9 a hpay5

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSWARSub
