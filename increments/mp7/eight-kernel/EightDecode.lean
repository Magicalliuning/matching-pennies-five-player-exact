import EightEdgeWitData
import EightEdgeCerts
import EightEval

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- Decoding-edge reduction on 7 vertices / 8 edges: if `H ⊆ {z j0 = true}` and `T ⊆ {z j0 = false}`,
peeling `e j0` leaves 5 vertices (`T5 = univ \ (e j0).val`) with `k + 1` pairs and `≤ 7 < 8` live edges →
killed immediately by `SevenEdge5.five_liveIn_ge_eight`! -/
lemma decoding8_edge_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (j0 : Fin 8)
    (hH_dec : ∀ z, (g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) = true → z j0 = true)
    (hT_dec : ∀ z, ((!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) = true → z j0 = false)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  classical
  let T5 : Finset (Fin 7) := Finset.univ \ (e j0).val
  have hT5_card : T5.card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (e j0).val)
    rw [(e j0).property] at this; simp at this; omega
  let p0 : Fin 8 → ℝ := Function.update p j0 0
  have hp0 : ∀ j, p0 j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    by_cases h : j = j0
    · subst h; simp [p0]
    · simp only [p0, Function.update_of_ne h]; exact hp j
  let q0 := mkQ8 p0 hp0 e
  let t0 := mkT8 e g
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
      (∏ j : {j : Fin 8 // j ≠ j0}, if br j then p0 j.1 else 1 - p0 j.1) =
      ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
    Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [p0, Function.update_of_ne hj]
  have hgT5 (i : Fin 7) (hi : i ∈ T5) (br : {j : Fin 8 // j ≠ j0} → Bool) :
      g i (eS (true, br)) = g i (eS (false, br)) := by
    have hnot : i ∉ (e j0).val := (Finset.mem_sdiff.mp hi).2
    refine hseen i _ _ fun j hj => ?_
    have hne : j ≠ j0 := fun h => hnot (h ▸ hj)
    simp [eS, hne]
  have hfac (bl : Bool) :
      eval8 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z
                        else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) ≤
      prob ⟨p j0, hp j0⟩ bl * col q0 t0 T5 bl := by
    rw [col_mkQ8_mkT8 p0 hp0 e he_inj g hseen T5 bl, Finset.mul_sum]
    unfold eval8
    rw [← Equiv.sum_comp eS, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro br _
    rw [hmu_sp p false br, hmu_sp p true br, hmu_sp p0 false br, hmu_sp p0 true br, hrest_eq br]
    simp only [p0, Function.update_self, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_mul, one_mul]
    have hprod_nn : 0 ≤ ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 :=
      Finset.prod_nonneg fun ⟨j, _⟩ _ => by cases br ⟨j, _⟩; exact sub_nonneg.mpr (hp j).2; exact (hp j).1
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte, prob]
      have hT_true : ((!g 0 (eS (true, br))) && (!g 1 (eS (true, br))) && (!g 2 (eS (true, br))) &&
          (!g 3 (eS (true, br))) && (!g 4 (eS (true, br))) && (!g 5 (eS (true, br))) && (!g 6 (eS (true, br)))) = false := by
        cases h : (!g 0 (eS (true, br))) && (!g 1 (eS (true, br))) && (!g 2 (eS (true, br))) &&
            (!g 3 (eS (true, br))) && (!g 4 (eS (true, br))) && (!g 5 (eS (true, br))) && (!g 6 (eS (true, br)))
        · rfl
        · have := hT_dec (eS (true, br)) h; simp [eS] at this
      rw [hT_true]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      have hind : (if ((!g 0 (eS (false, br))) && (!g 1 (eS (false, br))) && (!g 2 (eS (false, br))) &&
          (!g 3 (eS (false, br))) && (!g 4 (eS (false, br))) && (!g 5 (eS (false, br))) && (!g 6 (eS (false, br)))) = true then (1 : ℝ) else 0) ≤
          ∏ i ∈ T5, if g i (eS (false, br)) = true then (0 : ℝ) else 1 := by
        split_ifs with h
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          have hall : ∀ i : Fin 7, g i (eS (false, br)) = false := fun i => by
            fin_cases i
            · exact h.1.1.1.1.1.1
            · exact h.1.1.1.1.1.2
            · exact h.1.1.1.1.2
            · exact h.1.1.1.2
            · exact h.1.1.2
            · exact h.1.2
            · exact h.2
          rw [Finset.prod_eq_one fun i _ => by simp [hall i]]
        · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
      have hnn := mul_nonneg (sub_nonneg.mpr (hp j0).2) hprod_nn
      nlinarith [mul_le_mul_of_nonneg_left hind hnn]
    · simp only [↓reduceIte, prob]
      have hH_false : (g 0 (eS (false, br)) && g 1 (eS (false, br)) && g 2 (eS (false, br)) &&
          g 3 (eS (false, br)) && g 4 (eS (false, br)) && g 5 (eS (false, br)) && g 6 (eS (false, br))) = false := by
        cases h : g 0 (eS (false, br)) && g 1 (eS (false, br)) && g 2 (eS (false, br)) &&
            g 3 (eS (false, br)) && g 4 (eS (false, br)) && g 5 (eS (false, br)) && g 6 (eS (false, br))
        · rfl
        · have := hH_dec (eS (false, br)) h; simp [eS] at this
      rw [hH_false]; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
      have hind : (if (g 0 (eS (true, br)) && g 1 (eS (true, br)) && g 2 (eS (true, br)) &&
          g 3 (eS (true, br)) && g 4 (eS (true, br)) && g 5 (eS (true, br)) && g 6 (eS (true, br))) = true then (1 : ℝ) else 0) ≤
          ∏ i ∈ T5, if g i (eS (false, br)) = true then (1 : ℝ) else 0 := by
        split_ifs with h
        · simp only [Bool.and_eq_true] at h
          have hall : ∀ i : Fin 7, g i (eS (true, br)) = true := fun i => by
            fin_cases i
            · exact h.1.1.1.1.1.1
            · exact h.1.1.1.1.1.2
            · exact h.1.1.1.1.2
            · exact h.1.1.1.2
            · exact h.1.1.2
            · exact h.1.2
            · exact h.2
          rw [Finset.prod_eq_one fun i hi => by rw [← hgT5 i hi br, hall i]; simp]
        · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
      have hnn := mul_nonneg (hp j0).1 hprod_nn
      nlinarith [mul_le_mul_of_nonneg_left hind hnn]
  have hH_le : eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) ≤
      p j0 * col q0 t0 T5 true := by simpa [prob] using hfac true
  have hT_le : eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) ≤
      (1 - p j0) * col q0 t0 T5 false := by simpa [prob] using hfac false
  obtain ⟨u, hu⟩ := equalize_many a ⟨p j0, hp j0⟩ k 1
  have h1H : (a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) ≤
      (u : ℝ) ^ (k + 1) * col q0 t0 T5 true := by
    calc _ ≤ (a : ℝ) ^ k * (p j0 * col q0 t0 T5 true) := mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k)
      _ = ((a : ℝ) ^ k * p j0) * col q0 t0 T5 true := by ring
      _ ≤ (u : ℝ) ^ (k + 1) * col q0 t0 T5 true := mul_le_mul_of_nonneg_right (by simpa [prob] using hu true) (col_nn _ _ _ _)
  have h1T : (1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) ≤
      (1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T5 false := by
    calc _ ≤ (1 - (a : ℝ)) ^ k * ((1 - p j0) * col q0 t0 T5 false) := mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((1 - (a : ℝ)) ^ k * (1 - p j0)) * col q0 t0 T5 false := by ring
      _ ≤ (1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T5 false := mul_le_mul_of_nonneg_right (by simpa [prob] using hu false) (col_nn _ _ _ _)
  -- Embed `(q0, t0, T5)` into `n = 5 + 2*(k+1)` players and apply `SevenEdge5.five_liveIn_ge_eight`!
  let emb : Fin 7 ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let B : Finset (Fin n) := T5.map emb
  have hB5 : B.card = 5 := by rw [Finset.card_map, hT5_card]
  let liftD (d : Die 7) : Die n := ⟨d.val.map emb, by rw [Finset.card_map]; exact d.property⟩
  have hlift_inj : Function.Injective liftD := fun d1 d2 h => Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
  let qn : Die n → I := fun d => if h : ∃ d7 : Die 7, liftD d7 = d then q0 h.choose else 0
  have hqn_lift (d7 : Die 7) : qn (liftD d7) = q0 d7 := by
    dsimp only [qn]; rw [dif_pos ⟨d7, rfl⟩]; congr 1
    exact hlift_inj (Exists.choose_spec (⟨d7, rfl⟩ : ∃ x, liftD x = liftD d7))
  have hlive_B : (liveIn qn B).card ≤ 7 := by
    have hsub : liveIn qn B ⊆ ((Finset.univ.image e).erase (e j0)).map ⟨liftD, hlift_inj⟩ := by
      intro d hd; obtain ⟨hl, _⟩ := Finset.mem_filter.mp hd; rw [mem_live] at hl
      by_cases hex : ∃ d7 : Die 7, liftD d7 = d
      · obtain ⟨d7, rfl⟩ := hex; rw [hqn_lift] at hl
        by_cases he : ∃ j : Fin 8, e j = d7
        · obtain ⟨j, rfl⟩ := he
          have hj0 : j ≠ j0 := fun h => by
            rw [h] at hl; dsimp only [q0, mkQ8] at hl; rw [dif_pos ⟨j0, rfl⟩] at hl
            have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 := he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
            dsimp only at hl; rw [hch] at hl; simp [p0] at hl
          exact Finset.mem_map.mpr ⟨e j, Finset.mem_erase.mpr ⟨fun h => hj0 (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩, rfl⟩
        · dsimp only [q0, mkQ8] at hl; rw [dif_neg he] at hl; norm_num at hl
      · dsimp only [qn] at hl; rw [dif_neg hex] at hl; norm_num at hl
    have hcard : (((Finset.univ.image e).erase (e j0)).map ⟨liftD, hlift_inj⟩).card = 7 := by
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ j0)),
          Finset.card_image_of_injective _ he_inj]; simp
    exact (Finset.card_le_card hsub).trans hcard.le
  let tn : Table n := fun x s =>
    if hx : x.val < 7 then
      let i : Fin 7 := ⟨x.val, hx⟩
      t0 i (fun d7 => s ⟨liftD d7.val, by simp only [liftD, Finset.mem_map]; exact ⟨i, d7.property, rfl⟩⟩)
    else 0
  have hcol_B (bl : Bool) : col qn tn B bl = col q0 t0 T5 bl := by
    let embD : Die 7 ↪ Die n := ⟨liftD, hlift_inj⟩
    let En : Finset (Die n) := (Finset.univ : Finset (Die 7)).map embD
    have hmemD (d7 : Die 7) : liftD d7 ∈ En := Finset.mem_map.mpr ⟨d7, Finset.mem_univ d7, rfl⟩
    rw [col, col, avg_eq_sum_over_edges En qn]
    let eEn : (Outcome 7) ≃ (En → Bool) :=
      { toFun := fun z d => z (Finset.mem_map.mp d.2).choose
        invFun := fun b d7 => b ⟨liftD d7, hmemD d7⟩
        left_inv := fun z => funext fun d7 => by
          dsimp only; congr 1
          exact hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext (Finset.mem_map.mp hd).choose_spec.2 }
    rw [← Equiv.sum_comp eEn]
    change ∑ b : Outcome 7, _ = ∑ z : Outcome 7, mass q0 z * unanimous t0 T5 bl z
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : En, prob (qn d.1) (eEn b d)) = mass q0 b := by
      let eIdx : Die 7 ≃ En :=
        { toFun := fun d7 => ⟨liftD d7, hmemD d7⟩
          invFun := fun d => (Finset.mem_map.mp d.2).choose
          left_inv := fun d7 => hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
          right_inv := fun d => Subtype.ext (Finset.mem_map.mp d.2).choose_spec.2 }
      rw [← Equiv.prod_comp eIdx]; unfold mass
      apply Finset.prod_congr rfl; intro d7 _
      have hv : eEn b (eIdx d7) = b d7 := congrFun (eEn.left_inv b) d7
      change prob (qn (liftD d7)) (eEn b (eIdx d7)) = prob (q0 d7) (b d7)
      rw [hqn_lift, hv]
    let qB : Die n → I := fun d => if h : d ∈ En then (if eEn b ⟨d, h⟩ then 1 else 0) else qn d
    have havg_b : avg qB (fun z => unanimous tn B bl z) = unanimous t0 T5 bl b := by
      have hsupp : ∀ z : Outcome n, 0 < mass qB z → ∀ d7 : Die 7, z (liftD d7) = b d7 := fun z hz d7 => by
        have hmem : liftD d7 ∈ En := hmemD d7
        have hs := support.mp hz (liftD d7); dsimp only [qB] at hs; rw [dif_pos hmem] at hs
        have hv : eEn b ⟨liftD d7, hmem⟩ = b d7 := congrFun (eEn.left_inv b) d7
        rw [hv] at hs
        cases h1 : b d7 <;> cases h2 : z (liftD d7) <;> simp [h1, h2, prob] at hs ⊢
      change ∑ z : Outcome n, mass qB z * unanimous tn B bl z = _
      have hsum : ∑ z : Outcome n, mass qB z * unanimous tn B bl z =
          ∑ z : Outcome n, mass qB z * unanimous t0 T5 bl b := by
        apply Finset.sum_congr rfl; intro z _
        rcases (mass_good qB z).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · congr 1; unfold unanimous; dsimp only [B]; rw [Finset.prod_map]
          apply Finset.prod_congr rfl; intro i _
          apply congrArg (face bl); dsimp only [tn, emb, Function.Embedding.coeFn_mk]; rw [dif_pos (show (emb i).val < 7 from i.isLt)]
          apply congrArg (t0 i); funext d7; exact hsupp z hpos d7.val
      rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome n, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
    rw [hmu, havg_b]
  have hfpB : floorPay qn tn B (k + 1) u ≤ w := by
    by_contra! hgt
    have h8 := (five_liveIn_ge_eight ho (by omega) qn tn (by omega) hB5 u hw hgt).2.2
    omega
  have hEq : min ((u : ℝ) ^ (k + 1) * col q0 t0 T5 true) ((1 - (u : ℝ)) ^ (k + 1) * col q0 t0 T5 false) =
      floorPay qn tn B (k + 1) u := by simp only [floorPay, hcol_B]
  exact (min_le_min h1H h1T).trans (hEq.le.trans hfpB)

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
