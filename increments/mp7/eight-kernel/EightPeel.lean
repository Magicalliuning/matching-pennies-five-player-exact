import EightEdgeWitData
import EightEdgeCerts
import EightEval

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

/-- If vertex `i0` ignores edge `j0` (`(e j0).val = {i0, k0}`), averaging `k0`'s gate over `j0`
kills `e j0` (`|live| ≤ 7`), immediately yielding `≤ w` by `lift_bin7_floorPay_le`! -/
lemma peel_eval8_edge {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 : Fin 7) (hik : i0 ≠ k0) (j0 : Fin 8) (hpj : (e j0).val = {i0, k0})
    (hign : ∀ z, g i0 (Function.update z j0 false) = g i0 (Function.update z j0 true))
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
  let t' : Table 7 := fun i s =>
    if hi : i = k0 then
      ⟨(1 - p j0) * (if g i (fun j => if j = j0 then false else if h : i ∈ (e j).val then s ⟨e j, h⟩ else false) then (1 : ℝ) else 0) +
       p j0 * (if g i (fun j => if j = j0 then true else if h : i ∈ (e j).val then s ⟨e j, h⟩ else false) then (1 : ℝ) else 0),
       by have hp0 := (hp j0).1; have hp1 := (hp j0).2; split_ifs <;> linarith,
       by have hp0 := (hp j0).1; have hp1 := (hp j0).2; split_ifs <;> linarith⟩
    else
      if g i (fun j => if j = j0 then false else if h : i ∈ (e j).val then s ⟨e j, h⟩ else false) then 1 else 0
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
  -- Prove `col q' t' univ bl = eval8 p (all bl)`!
  have hcol_eq (bl : Bool) :
      col q' t' Finset.univ bl =
      eval8 p (fun z => if bl then g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z
                        else (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
    let E : Finset (Die 7) := Finset.univ.image e
    rw [col, avg_eq_sum_over_edges E q']
    let eE : (Fin 8 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    let eS : (Bool × ({j : Fin 8 // j ≠ j0} → Bool)) ≃ (Fin 8 → Bool) :=
      { toFun := fun ⟨x, br⟩ j => if h : j = j0 then x else br ⟨j, h⟩
        invFun := fun z => (z j0, fun j => z j.1)
        left_inv := fun ⟨x, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
        right_inv := fun z => funext fun j => by by_cases h : j = j0 <;> simp [h] }
    rw [← Equiv.sum_comp eE, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_bool]
    have hT0 : ∑ br : {j : Fin 8 // j ≠ j0} → Bool,
        (∏ d : E, prob (q' d.1) (eE (eS (true, br)) d)) *
        avg (fun d => if h : d ∈ E then (if eE (eS (true, br)) ⟨d, h⟩ then 1 else 0) else q' d)
          (fun z => unanimous t' Finset.univ bl z) = 0 := by
      apply Finset.sum_eq_zero; intro br _
      have hz : ∏ d : E, prob (q' d.1) (eE (eS (true, br)) d) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨e j0, Finset.mem_image_of_mem e (Finset.mem_univ j0)⟩)
        have hv : eE (eS (true, br)) ⟨e j0, Finset.mem_image_of_mem e (Finset.mem_univ j0)⟩ = true := by
          change eE.symm (eE (eS (true, br))) j0 = true; rw [eE.symm_apply_apply]; simp [eS]
        have hq0 : (q' (e j0) : ℝ) = 0 := by
          dsimp only [q', mkQ8]; rw [dif_pos ⟨j0, rfl⟩]; dsimp only
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 := he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          rw [hch]; simp [p']
        rw [hv]; simp [prob, hq0]
      rw [hz, zero_mul]
    rw [hT0, zero_add]
    unfold eval8
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro br _
    let bF := eS (false, br)
    let bT := eS (true, br)
    have hmu_r : (∏ d : E, prob (q' d.1) (eE bF d)) =
        ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 := by
      let eIdx : Fin 8 ≃ E :=
        { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hj0_val : prob (q' (eIdx j0).1) (eE bF (eIdx j0)) = 1 := by
        have hv : eE bF (eIdx j0) = false := by
          change eE.symm (eE bF) j0 = false; rw [eE.symm_apply_apply]; simp [bF, eS]
        have hq0 : (q' (e j0) : ℝ) = 0 := by
          dsimp only [q', mkQ8]; rw [dif_pos ⟨j0, rfl⟩]; dsimp only
          have hch : (⟨j0, rfl⟩ : ∃ x, e x = e j0).choose = j0 := he_inj (Exists.choose_spec (⟨j0, rfl⟩ : ∃ x, e x = e j0))
          rw [hch]; simp [p']
        change prob (q' (e j0)) (eE bF (eIdx j0)) = 1; rw [hv]; simp [prob, hq0]
      rw [hj0_val, one_mul, ← Finset.prod_coe_sort (Finset.univ.erase j0)]
      let eEr : {j : Fin 8 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _
      have hv : eE bF (eIdx j) = br ⟨j, hj⟩ := by
        change eE.symm (eE bF) j = br ⟨j, hj⟩; rw [eE.symm_apply_apply]; simp [bF, eS, hj]
      have hqj : (q' (e j) : ℝ) = p j := by
        dsimp only [q', mkQ8]; rw [dif_pos ⟨j, rfl⟩]; dsimp only
        have hch : (⟨j, rfl⟩ : ∃ x, e x = e j).choose = j := he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ x, e x = e j))
        rw [hch]; simp [p', hj]
      change prob (q' (e j)) (eE bF (eIdx j)) = _; rw [hv]; cases br ⟨j, hj⟩ <;> simp [prob, hqj]
    have hmu_sp (x : Bool) : mu8 p (eS (x, br)) =
        (if x then p j0 else 1 - p j0) * ∏ j : {j : Fin 8 // j ≠ j0}, if br j then p j.1 else 1 - p j.1 := by
      unfold mu8; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      congr 1; · simp [eS]
      · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
        let eEr : {j : Fin 8 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
          { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
    let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE bF ⟨d, h⟩ then 1 else 0) else q' d
    have hpure : avg qB (fun z => unanimous t' Finset.univ bl z) =
        ((1 - p j0) * (if bl then (if g k0 bF then (1 : ℝ) else 0) else (if g k0 bF then (0 : ℝ) else 1)) +
         p j0 * (if bl then (if g k0 bT then (1 : ℝ) else 0) else (if g k0 bT then (0 : ℝ) else 1))) *
        ∏ i ∈ Finset.univ.erase k0, if bl then (if g i bF then (1 : ℝ) else 0) else (if g i bF then (0 : ℝ) else 1) := by
      have hsupp : ∀ z : Outcome 7, 0 < mass qB z → ∀ j : Fin 8, z (e j) = bF j := fun z hz j => by
        have hmem : e j ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ j)
        have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hmem] at hs
        have hv : eE bF ⟨e j, hmem⟩ = bF j := congrFun (eE.left_inv bF) j
        rw [hv] at hs
        cases h1 : bF j <;> cases h2 : z (e j) <;> simp [h1, h2, prob] at hs ⊢
      change ∑ z : Outcome 7, mass qB z * unanimous t' Finset.univ bl z = _
      have hsum : ∑ z : Outcome 7, mass qB z * unanimous t' Finset.univ bl z =
          ∑ z : Outcome 7, mass qB z *
            (((1 - p j0) * (if bl then (if g k0 bF then (1 : ℝ) else 0) else (if g k0 bF then (0 : ℝ) else 1)) +
              p j0 * (if bl then (if g k0 bT then (1 : ℝ) else 0) else (if g k0 bT then (0 : ℝ) else 1))) *
             ∏ i ∈ Finset.univ.erase k0, if bl then (if g i bF then (1 : ℝ) else 0) else (if g i bF then (0 : ℝ) else 1)) := by
        apply Finset.sum_congr rfl; intro z _
        rcases (mass_good qB z).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · congr 1; unfold unanimous
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
          congr 1
          · have hgF : g k0 (fun j => if j = j0 then false else if h : k0 ∈ (e j).val then z (e j) else false) = g k0 bF :=
              hseen k0 _ _ fun j hj => by
                by_cases he : j = j0
                · subst he; simp [bF, eS]
                · simp [he, hj, hsupp z hpos j]
            have hgT : g k0 (fun j => if j = j0 then true else if h : k0 ∈ (e j).val then z (e j) else false) = g k0 bT :=
              hseen k0 _ _ fun j hj => by
                by_cases he : j = j0
                · subst he; simp [bT, eS]
                · simp only [if_neg he,dif_pos hj,hsupp z hpos j]; simp [bF,bT,eS,he]
            simp only [t', ↓reduceDIte, hgF, hgT]
            cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte]
            all_goals cases g k0 bF <;> cases g k0 bT <;> norm_num
          · apply Finset.prod_congr rfl; intro i hi
            have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
            have hgI : g i (fun j => if j = j0 then false else if h : i ∈ (e j).val then z (e j) else false) = g i bF :=
              hseen i _ _ fun j hj => by
                by_cases he : j = j0
                · subst he; simp [bF, eS]
                · simp [he, hj, hsupp z hpos j]
            simp only [t', dif_neg hne, hgI]
            cases bl <;> cases g i bF <;> simp [face]
      rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome 7, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
    have hother_eq (i : Fin 7) (hi : i ≠ k0) : g i bT = g i bF := by
      by_cases hii : i = i0
      · subst hii
        have hF : bF = Function.update bF j0 false := funext fun j => by by_cases h : j = j0 <;> simp [h, bF, eS]
        have hT : bT = Function.update bF j0 true := funext fun j => by by_cases h : j = j0 <;> simp [h, bF, bT, eS]
        rw [hT]; exact (hign bF).symm.trans (congrArg (g i) hF.symm)
      · refine hseen i bT bF fun j hj => ?_
        have hne : j ≠ j0 := fun h => by subst h; rw [hpj] at hj; simp [hi, hii] at hj
        simp [bT, bF, eS, hne]
    have hall_prod (b : Fin 8 → Bool) :
        (if (if bl then g 0 b && g 1 b && g 2 b && g 3 b && g 4 b && g 5 b && g 6 b
             else (!g 0 b) && (!g 1 b) && (!g 2 b) && (!g 3 b) && (!g 4 b) && (!g 5 b) && (!g 6 b)) = true
         then (1 : ℝ) else 0) =
        ∏ i : Fin 7, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1) := by
      rw [Fin.prod_univ_seven]
      cases bl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hinv (x : Bool) : (if x = true then (0 : ℝ) else 1) = if x = false then (1 : ℝ) else 0 := by cases x <;> simp
        simp_rw [hinv]; exact (prod_seven_bool_T _ _ _ _ _ _ _).symm
      · simp only [↓reduceIte]; exact (prod_seven_bool_H _ _ _ _ _ _ _).symm
    have hsplit_prod (b : Fin 8 → Bool) (h : ∀ i ≠ k0, g i b = g i bF) :
        (∏ i : Fin 7, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1)) =
        (if bl then (if g k0 b then (1 : ℝ) else 0) else (if g k0 b then (0 : ℝ) else 1)) *
        ∏ i ∈ Finset.univ.erase k0, if bl then (if g i bF then (1 : ℝ) else 0) else (if g i bF then (0 : ℝ) else 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1; apply Finset.prod_congr rfl; intro i hi; rw [h i (Finset.mem_erase.mp hi).1]
    rw [hmu_r, hpure, hmu_sp false, hmu_sp true, hall_prod bF, hall_prod bT,
        hsplit_prod bF (fun _ _ => rfl), hsplit_prod bT hother_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hH_eq : headPoly q' t' = eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) := by
    simpa [col, unanimous, headPoly, avg, face] using hcol_eq true
  have hT_eq : tailPoly q' t' = eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
    simpa [col, unanimous, tailPoly, avg, face] using hcol_eq false
  rw [← hH_eq, ← hT_eq]
  exact lift_bin7_floorPay_le ho hn h7k q' t' hlive7 a hw

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
