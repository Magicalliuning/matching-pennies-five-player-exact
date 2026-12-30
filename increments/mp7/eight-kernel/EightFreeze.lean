import EightEdgeWitData
import EightEdgeCerts
import EightEval

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- `H`-independent edge reduction on 7 vertices / 8 edges (`p j0 := 0` → `≤ 7` live edges → `lift_bin7_floorPay_le`). -/
lemma indepH8_edge_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 8)
    (hindH : ∀ z, (g 0 (Function.update z j0 false) && g 1 (Function.update z j0 false) &&
                   g 2 (Function.update z j0 false) && g 3 (Function.update z j0 false) &&
                   g 4 (Function.update z j0 false) && g 5 (Function.update z j0 false) &&
                   g 6 (Function.update z j0 false)) =
                  (g 0 (Function.update z j0 true) && g 1 (Function.update z j0 true) &&
                   g 2 (Function.update z j0 true) && g 3 (Function.update z j0 true) &&
                   g 4 (Function.update z j0 true) && g 5 (Function.update z j0 true) &&
                   g 6 (Function.update z j0 true)))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  classical
  let p' : Fin 8 → ℝ := Function.update p j0 0
  have hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases h : j = j0
    · subst h; simp [p']
    · simp only [p', Function.update_of_ne h]; exact hp j
  let q' := mkQ8 p' hp' e
  let t' := mkT8 e g
  have hlive7 : (live q').card ≤ 7 := by
    have hsub : live q' ⊆ (Finset.univ.image e).erase (e j0) := by
      intro d hd; rw [mem_live] at hd
      by_cases hex : ∃ j : Fin 8, e j = d
      · obtain ⟨j, rfl⟩ := hex
        have hj0 : j ≠ j0 := fun h => by
          rw [h] at hd; dsimp only [q', mkQ8] at hd; rw [dif_pos ⟨j0, rfl⟩] at hd
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 := he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          dsimp only at hd; rw [hch] at hd; simp [p'] at hd
        exact Finset.mem_erase.mpr ⟨fun h => hj0 (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      · dsimp only [q', mkQ8] at hd; rw [dif_neg hex] at hd; norm_num at hd
    have hcard : ((Finset.univ.image e).erase (e j0)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    exact (Finset.card_le_card hsub).trans hcard.le
  let eS : (Bool × ({j : Fin 8 // j ≠ j0} → Bool)) ≃ (Fin 8 → Bool) :=
    { toFun := fun ⟨x, br⟩ j => if h : j = j0 then x else br ⟨j, h⟩
      invFun := fun z => (z j0, fun j => z j.1)
      left_inv := fun ⟨x, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
  have hmu_sp (q : Fin 8 → ℝ) (x : Bool) (br : {j : Fin 8 // j ≠ j0} → Bool) :
      mu8 q (eS (x, br)) = (if x then q j0 else 1 - q j0) * ∏ j : {j : Fin 8 // j ≠ j0}, if br j then q j.1 else 1 - q j.1 := by
    unfold mu8; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    congr 1; · simp [eS]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
      let eEr : {j : Fin 8 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
  have hrest_eq (br : {j : Fin 8 // j ≠ j0} → Bool) :
      (∏ j : {j : Fin 8 // j ≠ j0}, if br j then p' j.1 else 1 - p' j.1) =
      ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
    Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [p', Function.update_of_ne hj]
  have hH_le : eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) ≤ headPoly q' t' := by
    have hqH : headPoly q' t' = eval8 p' (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) := by
      have := col_mkQ8_mkT8 p' hp' e he_inj g hseen Finset.univ true
      change col q' t' Finset.univ true = _; rw [this]; unfold eval8
      apply Finset.sum_congr rfl; intro b _; congr 1; dsimp only
      rw [Fin.prod_univ_seven]; exact prod_seven_bool_H _ _ _ _ _ _ _
    rw [hqH]; apply le_of_eq; unfold eval8
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    rw [hmu_sp p false br, hmu_sp p true br, hmu_sp p' false br, hmu_sp p' true br, hrest_eq br]
    have hF_eq : eS (false, br) = Function.update (eS (false, br)) j0 false := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hT_eq : eS (true, br) = Function.update (eS (false, br)) j0 true := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hind := hindH (eS (false, br)); rw [← hF_eq, ← hT_eq] at hind
    dsimp only; simp only [hind, p', Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
  have hT_le : eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) ≤ tailPoly q' t' := by
    have hqT : tailPoly q' t' = eval8 p' (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
      have := col_mkQ8_mkT8 p' hp' e he_inj g hseen Finset.univ false
      change col q' t' Finset.univ false = _; rw [this]; unfold eval8
      apply Finset.sum_congr rfl; intro b _; congr 1; dsimp only
      rw [Fin.prod_univ_seven]
      have hinv (x : Bool) : (if x = true then (0 : ℝ) else 1) = if x = false then (1 : ℝ) else 0 := by cases x <;> simp
      simp_rw [hinv]; exact prod_seven_bool_T _ _ _ _ _ _ _
    rw [hqT]; unfold eval8
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro br _
    rw [hmu_sp p false br, hmu_sp p true br, hmu_sp p' false br, hmu_sp p' true br, hrest_eq br]
    simp only [p', Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_mul, one_mul]
    have hprod_nn : 0 ≤ ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
      Finset.prod_nonneg fun ⟨j, _⟩ _ => by cases br ⟨j, _⟩; exact sub_nonneg.mpr (hp j).2; exact (hp j).1
    have hmono_T : (if ((!g 0 (eS (true, br))) && (!g 1 (eS (true, br))) && (!g 2 (eS (true, br))) &&
                        (!g 3 (eS (true, br))) && (!g 4 (eS (true, br))) && (!g 5 (eS (true, br))) &&
                        (!g 6 (eS (true, br)))) = true then (1 : ℝ) else 0) ≤
                   (if ((!g 0 (eS (false, br))) && (!g 1 (eS (false, br))) && (!g 2 (eS (false, br))) &&
                        (!g 3 (eS (false, br))) && (!g 4 (eS (false, br))) && (!g 5 (eS (false, br))) &&
                        (!g 6 (eS (false, br)))) = true then (1 : ℝ) else 0) := by
      have hle_b : ∀ j, eS (false, br) j = true → eS (true, br) j = true := fun j hj => by
        by_cases h : j = j0
        · subst h; simp [eS]
        · simpa [eS, h] using hj
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
        have hfl (i : Fin 7) (hi : g i (eS (true, br)) = false) : g i (eS (false, br)) = false := by
          cases hc : g i (eS (false, br))
          · rfl
          · exact absurd (hg_mono i _ _ hle_b hc) (by simp [hi])
        exact ⟨⟨⟨⟨⟨⟨hfl 0 h1.1.1.1.1.1.1, hfl 1 h1.1.1.1.1.1.2⟩, hfl 2 h1.1.1.1.1.2⟩,
          hfl 3 h1.1.1.1.2⟩, hfl 4 h1.1.1.2⟩, hfl 5 h1.1.2⟩, hfl 6 h1.2⟩
      · norm_num
      · exact le_rfl
    nlinarith [mul_nonneg (hp j0).1 hprod_nn, hmono_T]
  exact (min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (lift_bin7_floorPay_le ho hn h7k q' t' hlive7 a hw)

/-- `T`-independent edge reduction on 7 vertices / 8 edges (`p j0 := 1` → `≤ 7` live edges → `lift_bin7_floorPay_le`). -/
lemma indepT8_edge_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 8)
    (hindT : ∀ z, ((!g 0 (Function.update z j0 false)) && (!g 1 (Function.update z j0 false)) &&
                   (!g 2 (Function.update z j0 false)) && (!g 3 (Function.update z j0 false)) &&
                   (!g 4 (Function.update z j0 false)) && (!g 5 (Function.update z j0 false)) &&
                   (!g 6 (Function.update z j0 false))) =
                  ((!g 0 (Function.update z j0 true)) && (!g 1 (Function.update z j0 true)) &&
                   (!g 2 (Function.update z j0 true)) && (!g 3 (Function.update z j0 true)) &&
                   (!g 4 (Function.update z j0 true)) && (!g 5 (Function.update z j0 true)) &&
                   (!g 6 (Function.update z j0 true))))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  classical
  let p' : Fin 8 → ℝ := Function.update p j0 1
  have hp' : ∀ j, p' j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases h : j = j0
    · subst h; simp [p']
    · simp only [p', Function.update_of_ne h]; exact hp j
  let q' := mkQ8 p' hp' e
  let t' := mkT8 e g
  have hlive7 : (live q').card ≤ 7 := by
    have hsub : live q' ⊆ (Finset.univ.image e).erase (e j0) := by
      intro d hd; rw [mem_live] at hd
      by_cases hex : ∃ j : Fin 8, e j = d
      · obtain ⟨j, rfl⟩ := hex
        have hj0 : j ≠ j0 := fun h => by
          rw [h] at hd; dsimp only [q', mkQ8] at hd; rw [dif_pos ⟨j0, rfl⟩] at hd
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 := he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          dsimp only at hd; rw [hch] at hd; simp [p'] at hd
        exact Finset.mem_erase.mpr ⟨fun h => hj0 (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      · dsimp only [q', mkQ8] at hd; rw [dif_neg hex] at hd; norm_num at hd
    have hcard : ((Finset.univ.image e).erase (e j0)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    exact (Finset.card_le_card hsub).trans hcard.le
  let eS : (Bool × ({j : Fin 8 // j ≠ j0} → Bool)) ≃ (Fin 8 → Bool) :=
    { toFun := fun ⟨x, br⟩ j => if h : j = j0 then x else br ⟨j, h⟩
      invFun := fun z => (z j0, fun j => z j.1)
      left_inv := fun ⟨x, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
  have hmu_sp (q : Fin 8 → ℝ) (x : Bool) (br : {j : Fin 8 // j ≠ j0} → Bool) :
      mu8 q (eS (x, br)) = (if x then q j0 else 1 - q j0) * ∏ j : {j : Fin 8 // j ≠ j0}, if br j then q j.1 else 1 - q j.1 := by
    unfold mu8; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    congr 1; · simp [eS]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
      let eEr : {j : Fin 8 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
  have hrest_eq (br : {j : Fin 8 // j ≠ j0} → Bool) :
      (∏ j : {j : Fin 8 // j ≠ j0}, if br j then p' j.1 else 1 - p' j.1) =
      ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
    Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [p', Function.update_of_ne hj]
  have hH_le : eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) ≤ headPoly q' t' := by
    have hqH : headPoly q' t' = eval8 p' (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) := by
      have := col_mkQ8_mkT8 p' hp' e he_inj g hseen Finset.univ true
      change col q' t' Finset.univ true = _; rw [this]; unfold eval8
      apply Finset.sum_congr rfl; intro b _; congr 1; dsimp only
      rw [Fin.prod_univ_seven]; exact prod_seven_bool_H _ _ _ _ _ _ _
    rw [hqH]; unfold eval8
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro br _
    rw [hmu_sp p false br, hmu_sp p true br, hmu_sp p' false br, hmu_sp p' true br, hrest_eq br]
    simp only [p', Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, one_mul]
    have hprod_nn : 0 ≤ ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
      Finset.prod_nonneg fun ⟨j, _⟩ _ => by cases br ⟨j, _⟩; exact sub_nonneg.mpr (hp j).2; exact (hp j).1
    have hmono_H : (if (g 0 (eS (false, br)) && g 1 (eS (false, br)) && g 2 (eS (false, br)) &&
                        g 3 (eS (false, br)) && g 4 (eS (false, br)) && g 5 (eS (false, br)) &&
                        g 6 (eS (false, br))) = true then (1 : ℝ) else 0) ≤
                   (if (g 0 (eS (true, br)) && g 1 (eS (true, br)) && g 2 (eS (true, br)) &&
                        g 3 (eS (true, br)) && g 4 (eS (true, br)) && g 5 (eS (true, br)) &&
                        g 6 (eS (true, br))) = true then (1 : ℝ) else 0) := by
      have hle_b : ∀ j, eS (false, br) j = true → eS (true, br) j = true := fun j hj => by
        by_cases h : j = j0
        · subst h; simp [eS]
        · simpa [eS, h] using hj
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨⟨⟨⟨⟨⟨hg_mono 0 _ _ hle_b h1.1.1.1.1.1.1, hg_mono 1 _ _ hle_b h1.1.1.1.1.1.2⟩,
          hg_mono 2 _ _ hle_b h1.1.1.1.1.2⟩, hg_mono 3 _ _ hle_b h1.1.1.1.2⟩,
          hg_mono 4 _ _ hle_b h1.1.1.2⟩, hg_mono 5 _ _ hle_b h1.1.2⟩, hg_mono 6 _ _ hle_b h1.2⟩
      · norm_num
      · exact le_rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr (hp j0).2) hprod_nn, hmono_H]
  have hT_le : eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) ≤ tailPoly q' t' := by
    have hqT : tailPoly q' t' = eval8 p' (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
      have := col_mkQ8_mkT8 p' hp' e he_inj g hseen Finset.univ false
      change col q' t' Finset.univ false = _; rw [this]; unfold eval8
      apply Finset.sum_congr rfl; intro b _; congr 1; dsimp only
      rw [Fin.prod_univ_seven]
      have hinv (x : Bool) : (if x = true then (0 : ℝ) else 1) = if x = false then (1 : ℝ) else 0 := by cases x <;> simp
      simp_rw [hinv]; exact prod_seven_bool_T _ _ _ _ _ _ _
    rw [hqT]; apply le_of_eq; unfold eval8
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    rw [hmu_sp p false br, hmu_sp p true br, hmu_sp p' false br, hmu_sp p' true br, hrest_eq br]
    have hF_eq : eS (false, br) = Function.update (eS (false, br)) j0 false := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hT_eq : eS (true, br) = Function.update (eS (false, br)) j0 true := funext fun j => by by_cases h : j = j0 <;> simp [h, eS]
    have hind := hindT (eS (false, br)); rw [← hF_eq, ← hT_eq] at hind
    dsimp only; simp only [hind, p', Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
  exact (min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
    (lift_bin7_floorPay_le ho hn h7k q' t' hlive7 a hw)

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
