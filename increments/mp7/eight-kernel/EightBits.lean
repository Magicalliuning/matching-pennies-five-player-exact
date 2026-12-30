import EightEdgeWitData
import EightEdgeCerts
import EightEmbedding

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

lemma nat_add_eq_or {a b : ℕ} (h : (a &&& b) = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (·.testBit (k + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hk
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [← Nat.testBit_succ, Nat.testBit_or]
      have h0 : (a &&& b).testBit 0 = false := by rw [h]; rfl
      have h0' : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0'
      have ha_lt : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb_lt : b % 2 < 2 := Nat.mod_lt b (by decide)
      have hab_lt : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hrec := ih (a / 2) ha2 hdiv
      have h1 := Nat.div_add_mod a 2
      have h2 := Nat.div_add_mod b 2
      have h3 := Nat.div_add_mod (a ||| b) 2
      have hmod_sum : a % 2 + b % 2 = (a ||| b) % 2 := by
        revert h0 h0'
        generalize a % 2 = x at ha_lt ⊢
        generalize b % 2 = y at hb_lt ⊢
        generalize (a ||| b) % 2 = z at hab_lt ⊢
        interval_cases x <;> interval_cases y <;> interval_cases z <;> decide
      omega

lemma testBit_foldl_or256 (P : ℕ → Bool) (r : ℕ) :
    ((List.range 256).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0).testBit r =
    (decide (r < 256) && P r) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a z => if P z then a ||| (2 ^ z) else a) acc).testBit r =
      (acc.testBit r || (decide (r ∈ l) && P r)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      cases hPx : P x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrx : r = x
        · subst hrx; simp [hPx]
        · simp [hrx]
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hrx : r = x
        · subst hrx; simp [hPx]
        · have hne : x ≠ r := fun h => hrx h.symm
          simp [hrx, hne]
  rw [hgen, Nat.zero_testBit, Bool.false_or]
  simp [List.mem_range]

lemma testBit_bits8_lt (u : Fin 8 → Bool) : bits8 u < 256 := by
  unfold bits8; cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;>
    cases u 4 <;> cases u 5 <;> cases u 6 <;> cases u 7 <;> decide

lemma testBit_bits8_coord (u : Fin 8 → Bool) (e : Fin 8) :
    ((bits8 u / 2 ^ e.val) &&& 1) = if u e then 1 else 0 := by
  rw [Nat.and_one_is_mod]; unfold bits8
  set a0 := if u 0 then 1 else 0
  set a1 := if u 1 then 1 else 0
  set a2 := if u 2 then 1 else 0
  set a3 := if u 3 then 1 else 0
  set a4 := if u 4 then 1 else 0
  set a5 := if u 5 then 1 else 0
  set a6 := if u 6 then 1 else 0
  set a7 := if u 7 then 1 else 0
  have h0 : a0 ≤ 1 := by simp only [a0]; split_ifs <;> decide
  have h1 : a1 ≤ 1 := by simp only [a1]; split_ifs <;> decide
  have h2 : a2 ≤ 1 := by simp only [a2]; split_ifs <;> decide
  have h3 : a3 ≤ 1 := by simp only [a3]; split_ifs <;> decide
  have h4 : a4 ≤ 1 := by simp only [a4]; split_ifs <;> decide
  have h5 : a5 ≤ 1 := by simp only [a5]; split_ifs <;> decide
  have h6 : a6 ≤ 1 := by simp only [a6]; split_ifs <;> decide
  have h7 : a7 ≤ 1 := by simp only [a7]; split_ifs <;> decide
  have s1 : (if u 1 then 2 else 0) = 2 * a1 := by simp only [a1]; split_ifs <;> rfl
  have s2 : (if u 2 then 4 else 0) = 4 * a2 := by simp only [a2]; split_ifs <;> rfl
  have s3 : (if u 3 then 8 else 0) = 8 * a3 := by simp only [a3]; split_ifs <;> rfl
  have s4 : (if u 4 then 16 else 0) = 16 * a4 := by simp only [a4]; split_ifs <;> rfl
  have s5 : (if u 5 then 32 else 0) = 32 * a5 := by simp only [a5]; split_ifs <;> rfl
  have s6 : (if u 6 then 64 else 0) = 64 * a6 := by simp only [a6]; split_ifs <;> rfl
  have s7 : (if u 7 then 128 else 0) = 128 * a7 := by simp only [a7]; split_ifs <;> rfl
  rw [s1, s2, s3, s4, s5, s6, s7]
  fin_cases e
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 1 % 2 = a0; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 2 % 2 = a1; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 4 % 2 = a2; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 8 % 2 = a3; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 16 % 2 = a4; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 32 % 2 = a5; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 64 % 2 = a6; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6 + 128 * a7) / 128 % 2 = a7; omega

lemma mask0_8_testBit_nat :
    (List.range 8).all (fun e => (List.range 256).all (fun r =>
      (mask0 e).testBit r == (((r / 2 ^ e) &&& 1) == 0))) = true := by decide

lemma mask1_8_testBit_nat :
    (List.range 8).all (fun e => (List.range 256).all (fun r =>
      (mask1 e).testBit r == (((r / 2 ^ e) &&& 1) == 1))) = true := by decide

lemma mask0_8_testBit (e : Fin 8) (u : Fin 8 → Bool) :
    (mask0 e.val).testBit (bits8 u) = !(u e) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp mask0_8_testBit_nat e.val (List.mem_range.mpr e.isLt))
    (bits8 u) (List.mem_range.mpr (testBit_bits8_lt u))
  rw [beq_iff_eq, testBit_bits8_coord u e] at h1
  rw [h1]; cases u e <;> rfl

lemma mask1_8_testBit (e : Fin 8) (u : Fin 8 → Bool) :
    (mask1 e.val).testBit (bits8 u) = u e := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp mask1_8_testBit_nat e.val (List.mem_range.mpr e.isLt))
    (bits8 u) (List.mem_range.mpr (testBit_bits8_lt u))
  rw [beq_iff_eq, testBit_bits8_coord u e] at h1
  rw [h1]; cases u e <;> rfl

lemma bits8_update_add (u : Fin 8 → Bool) (e : Fin 8) (hu : u e = false) :
    bits8 (Function.update u e true) = bits8 u + 2 ^ e.val := by
  unfold bits8
  match e with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [hu] <;> omega

lemma pow2pow_eq (e : Fin 8) : pow2pow e.val = 2 ^ (2 ^ e.val) := by
  fin_cases e <;> rfl

lemma testBit_ALL256 (r : ℕ) (hr : r < 256) : ALL256.testBit r = true := by
  have h : ALL256 = 2 ^ 256 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr

lemma testBit_sub_ALL256 (x : ℕ) (hx : x ≤ ALL256) (r : ℕ) (hr : r < 256) :
    (ALL256 - x).testBit r = !(x.testBit r) := by
  have h1 : ALL256 = 2 ^ 256 - 1 := by decide
  have hxlt : x < 2 ^ 256 := by rw [h1] at hx; omega
  have hxor : ALL256 - x = ALL256 ^^^ x := by
    have hadd : x + (ALL256 ^^^ x) = ALL256 := by
      have hdisj : (x &&& (ALL256 ^^^ x)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
        by_cases hk : k < 256
        · rw [testBit_ALL256 k hk]; cases x.testBit k <;> rfl
        · have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          rw [hx0]; rfl
      rw [nat_add_eq_or hdisj]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_xor]
      by_cases hk : k < 256
      · rw [testBit_ALL256 k hk]; cases x.testBit k <;> rfl
      · have hx0 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hA0 : ALL256.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : ALL256 < 2 ^ 256) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [hx0, hA0]; rfl
    exact Nat.sub_eq_of_eq_add' hadd.symm
  rw [hxor, Nat.testBit_xor, testBit_ALL256 r hr]; cases x.testBit r <;> rfl

lemma foldl_or_le_ALL256 (P : ℕ → Bool) :
    (List.range 256).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 ≤ ALL256 := by
  have hlt : (List.range 256).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0 < 2 ^ 256 := by
    by_contra hc; push Not at hc
    -- Wait: prove via `testBit` bound: every bit `≥ 256` is `false`!
    have hge : ∀ k ≥ 256, ((List.range 256).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0).testBit k = false := by
      intro k hk; rw [testBit_foldl_or256]; simp [show ¬ k < 256 by omega]
    set X := (List.range 256).foldl (fun acc z => if P z then acc ||| (2 ^ z) else acc) 0
    have hpos : 0 < X / 2 ^ 256 := Nat.div_pos hc (by positivity)
    let k := Nat.log2 (X / 2 ^ 256)
    have hk_bit : (X / 2 ^ 256).testBit k = true := Nat.testBit_log2 (Nat.ne_of_gt hpos)
    have hX_bit : X.testBit (256 + k) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
      simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hk_bit
    have := hge (256 + k) (by omega)
    rw [hX_bit] at this; exact Bool.false_ne_true this.symm
  have hA : ALL256 = 2 ^ 256 - 1 := by decide
  omega

lemma evalMask8_mono {m1 m2 : ℕ} (hsub : (m1 &&& m2) = m1)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) :
    evalMask8 m1 p ≤ evalMask8 m2 p := by
  unfold evalMask8; apply Finset.sum_le_sum; intro u _
  have hmu : 0 ≤ ∏ e : Fin 8, if u e then p e else 1 - p e :=
    Finset.prod_nonneg fun e _ => by cases u e <;> simp [(hp e).1, sub_nonneg.mpr (hp e).2]
  apply mul_le_mul_of_nonneg_left _ hmu
  have hb := congrArg (fun x => x.testBit (bits8 u)) hsub
  rw [Nat.testBit_and] at hb
  cases h1 : m1.testBit (bits8 u) <;> cases h2 : m2.testBit (bits8 u) <;> simp [h1, h2] at hb ⊢

def pullbackMask8 (ep : Fin 8 → Fin 8) (fl : Bool) (orb : ℕ) : ℕ :=
  (List.range 256).foldl (fun acc z =>
    let z2 :=
      (List.finRange 8).foldl (fun a e =>
        let bit := (z / 2 ^ e.val) &&& 1
        let bit' := if fl then 1 - bit else bit
        a ||| (bit' * 2 ^ (ep e).val)) 0
    if orb.testBit z2 then acc ||| (2 ^ z) else acc) 0
lemma evalMask8_pullback (σ : Equiv.Perm (Fin 8)) (fl : Bool) (orb : ℕ)
    (p : Fin 8 → ℝ) :
    evalMask8 (pullbackMask8 σ fl orb) p =
    evalMask8 orb (fun e => if fl then 1 - p (σ.symm e) else p (σ.symm e)) := by
  let act : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
    { toFun := fun u e => if fl then !(u (σ.symm e)) else u (σ.symm e)
      invFun := fun v e => if fl then !(v (σ e)) else v (σ e)
      left_inv := fun u => funext fun e => by cases fl <;> simp
      right_inv := fun v => funext fun e => by cases fl <;> simp }
  unfold evalMask8
  rw [← Equiv.sum_comp act.symm]
  apply Finset.sum_congr rfl; intro v _
  -- Check `pullbackMask8` testBit matches `orb.testBit (bits8 v)` AND product weights match!
  set u := act.symm v
  have hwt : (∏ e : Fin 8, if u e then p e else 1 - p e) =
      ∏ e : Fin 8, if v e then (if fl then 1 - p (σ.symm e) else p (σ.symm e))
                   else 1 - (if fl then 1 - p (σ.symm e) else p (σ.symm e)) := by
    conv_rhs => rw [← Equiv.prod_comp σ]
    apply Finset.prod_congr rfl; intro e _
    simp only [u, act, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
    cases fl
    · simp
    · simp only [↓reduceIte, Bool.not_eq_true']
      by_cases hv : v (σ e) = true <;> simp [hv]
  have hbit : (pullbackMask8 σ fl orb).testBit (bits8 u) = orb.testBit (bits8 v) := by
    unfold pullbackMask8
    rw [testBit_foldl_or256, decide_eq_true (testBit_bits8_lt u), Bool.true_and]
    congr 1
    -- Show the inner `foldl` computes `bits8 v`!
    have hfold_bit : ∀ r : ℕ,
        ((List.finRange 8).foldl (fun a e =>
          let bit := (bits8 u / 2 ^ e.val) &&& 1
          let bit' := if fl then 1 - bit else bit
          a ||| (bit' * 2 ^ (σ e).val)) 0).testBit r = (bits8 v).testBit r := by
      intro r
      have hgen : ∀ (l : List (Fin 8)) (acc : ℕ),
          (l.foldl (fun a e =>
            let bit := (bits8 u / 2 ^ e.val) &&& 1
            let bit' := if fl then 1 - bit else bit
            a ||| (bit' * 2 ^ (σ e).val)) acc).testBit r =
          (acc.testBit r || l.any (fun e => decide ((σ e).val = r) && v (σ e))) := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.any_cons]
          rw [ih]
          have hbit_x : (if fl then 1 - ((bits8 u / 2 ^ x.val) &&& 1) else ((bits8 u / 2 ^ x.val) &&& 1)) =
              if v (σ x) then 1 else 0 := by
            rw [testBit_bits8_coord u x]
            simp only [u, act, Equiv.coe_fn_symm_mk]
            by_cases hfl : fl = true <;> by_cases hvx : v (σ x) = true <;> simp [hfl, hvx]
          rw [hbit_x]
          cases hvx : v (σ x)
          · simp
          · simp only [↓reduceIte, one_mul, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true]
            ac_rfl
      rw [hgen, Nat.zero_testBit, Bool.false_or]
      by_cases hr : r < 8
      · let fr : Fin 8 := ⟨r, hr⟩
        have hlhs : (List.finRange 8).any (fun e => decide ((σ e).val = r) && v (σ e)) = v fr := by
          cases hvr : v fr
          · rw [Bool.eq_false_iff]; intro h
            rw [List.any_eq_true] at h
            obtain ⟨e, _, he⟩ := h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at he
            have hse : σ e = fr := Fin.ext he.1
            rw [hse, hvr] at he; exact Bool.false_ne_true he.2
          · rw [List.any_eq_true]
            refine ⟨σ.symm fr, List.mem_finRange _, ?_⟩
            simp [fr, hvr]
        rw [hlhs]
        have hv_bit : (bits8 v).testBit r = v fr := by
          have := testBit_bits8_coord v fr
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, this]; cases v fr <;> rfl
        exact hv_bit.symm
      · have hlhs : (List.finRange 8).any (fun e => decide ((σ e).val = r) && v (σ e)) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
          obtain ⟨e, _, he⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he
          have := (σ e).isLt; omega
        have hrhs : (bits8 v).testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (testBit_bits8_lt v) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ r by omega)))
        rw [hlhs, hrhs]
    exact Nat.eq_of_testBit_eq hfold_bit
  rw [hwt, hbit]

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
