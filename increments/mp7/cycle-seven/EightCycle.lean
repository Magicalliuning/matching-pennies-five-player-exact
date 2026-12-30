import EightEmbedding

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3


noncomputable section

set_option maxHeartbeats 4500000 in
/-- Any 7-player `C₇` witness scores `≤ w_m` for **ALL odd `n = 7 + 2k ≥ 7`** (`m = (n - 3)/2 = k + 2`).
Proof:
- If any vertex ignores an incident edge: peel that edge → a degree-1 leaf → `leaf_peel` → 5 players
  with `≤ 5` edges → killed by `SevenEdge5.five_liveIn_ge_eight`!
- Otherwise every vertex is essential `AND` or `OR`.
  - If some adjacent pair `(i, i+1)` has one `AND` and one `OR`, their shared edge `pair i` is a
    decoding edge (up to complement) → peel `{v i, v (i+1)}` → 5 players with `≤ 4` edges →
    killed by `SevenEdge5.five_liveIn_ge_eight`!
  - Otherwise all 7 vertices are `AND` (or all 7 are `OR`, reducing by complement to all-`AND`) →
    `SixEdge.c7_aaaaa_bound` gives `H * T ≤ 47/10000 < 4832/1000000` →
    `EightEdgeK3.mul_le_4832_lt` gives `< w_m` for ALL `k ≥ 0`! -/
theorem c7_all_odd_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)} (_hS : S.card = 7)
    (v : Fin 7 → Fin n) (hv_inj : Function.Injective v) (hSeq : S = Finset.univ.image v)
    (hc7 : ∀ i j : Fin 7, Adj p (v i) (v j) ↔ (j = i + 1 ∨ i = j + 1))
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  classical
  have hmk : (n - 3) / 2 = k + 2 := by omega
  let pair (i : Fin 7) : Die 7 := ⟨{i, i + 1}, Finset.card_pair fun h => by fin_cases i <;> simp at h⟩
  have hpair_inj : Function.Injective pair := fun i j h => by
    have heq : ({i, i + 1} : Finset (Fin 7)) = {j, j + 1} := congrArg Subtype.val h
    have hi : i ∈ ({j, j + 1} : Finset (Fin 7)) := by rw [← heq]; simp
    have hi1 : i + 1 ∈ ({j, j + 1} : Finset (Fin 7)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi1
    revert hi hi1; fin_cases i <;> fin_cases j <;> decide
  let E : Finset (Die 7) := Finset.univ.image pair
  have hcovE : BinaryReduction.Sparse.Covers E := fun i =>
    ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair]⟩
  have hcov_in : ∀ d ∈ liveIn p S, ∃ dm ∈ E, dm.val.image v = d.val := by
    intro d hd
    have hdl := (Finset.mem_filter.mp hd).1
    have hds := (Finset.mem_filter.mp hd).2
    obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
    have hxS : x ∈ S := hds (by rw [hdeq]; simp)
    have hyS : y ∈ S := hds (by rw [hdeq]; simp)
    rw [hSeq] at hxS hyS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    have h1 := (hc7 i j).mp ⟨d, hdl, by rw [hdeq]; simp, by rw [hdeq]; simp, hxy⟩
    rcases h1 with rfl | rfl
    · exact ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i), by simp [pair, hdeq]⟩
    · exact ⟨pair j, Finset.mem_image_of_mem pair (Finset.mem_univ j), by simp [pair, hdeq, Finset.pair_comm]⟩
  obtain ⟨q7, t7, ht7, hlive7, hH_le, hT_le⟩ := reduce_to_binK p t v hv_inj hSeq E hcovE hcov_in
  have hfp_le : floorPay p t S k a ≤
      min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) :=
    min_le_min (mul_le_mul_of_nonneg_left hH_le (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT_le (pow_nonneg (sub_nonneg.mpr a.property.2) k))
  -- Extract binary monotone gates `g : Fin 7 → Bool → Bool → Bool` on the 7 cycle edges!
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q7) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (b : Fin 7 → Bool) : Outcome 7 := fun d =>
    if h : ∃ i : Fin 7, pair i = d then b h.choose else z0 d
  let g (i : Fin 7) (x y : Bool) : Bool :=
    decide ((t7 i fun d => base (Function.update (Function.update (fun _ => false) (i + 6) x) i y) d.val : ℝ) = 1)
  have hinc (i j : Fin 7) (hm : i ∈ (pair j).val) : j = i + 6 ∨ j = i := by
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hm
    revert hm; fin_cases i <;> fin_cases j <;> decide
  have hg_mono (i : Fin 7) : ∀ x x' y y', (x = true → x' = true) → (y = true → y' = true) →
      g i x y = true → g i x' y' = true := fun x x' y y' hx hy hg => by
    simp only [g, decide_eq_true_eq] at hg ⊢
    have hne : i + 6 ≠ i := by fin_cases i <;> decide
    have hm := @ht7.1 i (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) x) i y) d.val)
      (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) x') i y') d.val) (fun d => by
      by_cases h : ∃ j : Fin 7, pair j = d.val
      · simp only [base, h, ↓reduceDIte]
        rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h6 | h0
        · rw [h6]; simp only [Function.update_of_ne hne, Function.update_self]
          cases x; · exact Bool.false_le _
          · rw [hx rfl]
        · rw [h0]; simp only [Function.update_self]
          cases y; · exact Bool.false_le _
          · rw [hy rfl]
      · simp only [base, h, ↓reduceDIte]; exact le_rfl)
    exact le_antisymm (t7 i _).property.2 (hg ▸ hm)
  let pr : Fin 7 → ℝ := fun i => (q7 (pair i) : ℝ)
  have hpr (i : Fin 7) : pr i ∈ Set.Icc (0 : ℝ) 1 := (q7 (pair i)).property
  have hHT_eq (bl : Bool) :
      avg q7 (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
      ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
        ∏ i : Fin 7, if bl then (if g i (b (i + 6)) (b i) then (1 : ℝ) else 0)
                           else (if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
    rw [avg_eq_sum_over_edges E q7]
    let eE : (Fin 7 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b i => b ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
        left_inv := fun b => funext fun i => by
          dsimp only; congr 1
          exact hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (q7 d.1) (eE b d)) = ∏ i : Fin 7, if b i then pr i else 1 - pr i := by
      let eIdx : Fin 7 ≃ E :=
        { toFun := fun i => ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun i => hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]; apply Finset.prod_congr rfl; intro i _
      have hv : eE b (eIdx i) = b i := congrFun (eE.left_inv b) i
      change prob (q7 (pair i)) (eE b (eIdx i)) = _
      rw [hv]; cases b i <;> simp [prob, pr]
    let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else q7 d
    have hpure : avg qB (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
        ∏ i : Fin 7, if bl then (if g i (b (i + 6)) (b i) then (1 : ℝ) else 0)
                           else (if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
      have hc : ∀ z : Outcome 7, 0 < mass qB z → z = base b := by
        intro z hz; funext d
        by_cases hd : d ∈ E
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
          have hb_eq : base b (pair i) = b i := by
            dsimp only [base]; rw [dif_pos ⟨i, rfl⟩]; congr 1
            exact hpair_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, pair j = pair i))
          rw [hb_eq]
          have hs := support.mp hz (pair i); dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eE b ⟨pair i, hd⟩ = b i := congrFun (eE.left_inv b) i
          rw [hv] at hs
          cases h1 : b i <;> cases h2 : z (pair i) <;> simp [h1, h2, prob] at hs ⊢
        · have hb_out : base b d = z0 d := by
            dsimp only [base]; rw [dif_neg fun ⟨i, hi⟩ => hd (hi ▸ Finset.mem_image_of_mem pair (Finset.mem_univ i))]
          rw [hb_out]
          have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q7 := fun hl => hd (hlive7 hl); rw [mem_live] at hdead; push Not at hdead
          rcases (q7 d).property.1.eq_or_lt with h0 | h0
          · have h0' : z0 d = false := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have h' : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [h', h0']
          · have h1 : (q7 d : ℝ) = 1 := le_antisymm (q7 d).property.2 (hdead h0)
            have h0' : z0 d = true := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have h' : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [h', h0']
      change ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) = _
      have hsum : ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
          ∑ z, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => base b d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hp'
          · rw [← h0, zero_mul, zero_mul]
          · rw [hc z hp']
      rw [hsum, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      apply Finset.prod_congr rfl; intro i _
      have heq_s : (fun d : SeenDie 7 i => base b d.val) =
          (fun d : SeenDie 7 i => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) := by
        funext d; dsimp only [base]; split_ifs with h
        · have hne : i + 6 ≠ i := by fin_cases i <;> decide
          rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h6 | h0
          · rw [h6]; simp
          · rw [h0]; simp
        · rfl
      have hfv : (t7 i fun d => base b d.val : ℝ) = if g i (b (i + 6)) (b i) then 1 else 0 := by
        rw [heq_s]
        rcases ht7.2 i (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) with h0 | h1
        · simp [g, h0]
        · simp [g, h1]
      change face bl (t7 i fun d => base b d.val) = _
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfv]
      all_goals split_ifs <;> norm_num
    rw [hmu, hpure]
  -- Helper: any decoding edge `j0` (H ⊆ {b j0 = true}, T ⊆ {b j0 = false} OR swapped) kills via `five_liveIn_ge_eight`!
  have hkill_pair (j0 : Fin 7) (fl : Bool)
      (hH_dec : ∀ b : Fin 7 → Bool, (∀ i, g i (b (i + 6)) (b i) = true) → b j0 = !fl)
      (hT_dec : ∀ b : Fin 7 → Bool, (∀ i, g i (b (i + 6)) (b i) = false) → b j0 = fl) :
      min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) ≤ w := by
    let p0 : Die 7 → I := Function.update q7 (pair j0) 0
    let T5 : Finset (Fin 7) := Finset.univ \ (pair j0).val
    have hT5_card : T5.card = 5 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pair j0).val)
      rw [(pair j0).property] at this; simp at this; omega
    -- Bound `headPoly q7 t7` and `tailPoly q7 t7` by `prob (q7 (pair j0)) _ * col p0 t7 T5 _`!
    have hcol_T5 (bl : Bool) :
        col p0 t7 T5 bl =
        ∑ br : {j : Fin 7 // j ≠ j0} → Bool,
          (∏ j : {j : Fin 7 // j ≠ j0}, if br j then pr j.1 else 1 - pr j.1) *
          ∏ i ∈ T5, if bl then (if g i (if h : i + 6 = j0 then false else br ⟨i + 6, h⟩) (if h : i = j0 then false else br ⟨i, h⟩) then (1 : ℝ) else 0)
                          else (if g i (if h : i + 6 = j0 then false else br ⟨i + 6, h⟩) (if h : i = j0 then false else br ⟨i, h⟩) then (0 : ℝ) else 1) := by
      -- Since `p0 (pair j0) = 0`, we evaluate `col p0 t7 T5 bl` by splitting over `E`!
      rw [col, avg_eq_sum_over_edges E p0]
      let eE : (Fin 7 → Bool) ≃ (E → Bool) :=
        { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
          invFun := fun b i => b ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
          left_inv := fun b => funext fun i => by
            dsimp only; congr 1
            exact hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
          right_inv := fun b => funext fun ⟨d, hd⟩ => by
            dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
      let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
        { toFun := fun ⟨x, br⟩ j => if h : j = j0 then x else br ⟨j, h⟩
          invFun := fun b => (b j0, fun j => b j.1)
          left_inv := fun ⟨x, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun b => funext fun j => by by_cases h : j = j0 <;> simp [h] }
      rw [← Equiv.sum_comp eE, ← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_bool]
      have hterm_true : ∑ br : {j : Fin 7 // j ≠ j0} → Bool,
          (∏ d : E, prob (p0 d.1) (eE (eS (true, br)) d)) *
          avg (fun d => if h : d ∈ E then (if eE (eS (true, br)) ⟨d, h⟩ then 1 else 0) else p0 d)
            (fun z => unanimous t7 T5 bl z) = 0 := by
        apply Finset.sum_eq_zero; intro br _
        have hz : ∏ d : E, prob (p0 d.1) (eE (eS (true, br)) d) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨pair j0, Finset.mem_image_of_mem pair (Finset.mem_univ j0)⟩)
          have hv : eE (eS (true, br)) ⟨pair j0, Finset.mem_image_of_mem pair (Finset.mem_univ j0)⟩ = true := by
            change eE.symm (eE (eS (true, br))) j0 = true
            rw [eE.symm_apply_apply]; simp [eS]
          rw [hv]; simp [p0, prob]
        rw [hz, zero_mul]
      rw [hterm_true, zero_add]
      apply Finset.sum_congr rfl; intro br _
      let b := eS (false, br)
      have hmu : (∏ d : E, prob (p0 d.1) (eE b d)) =
          ∏ j : {j : Fin 7 // j ≠ j0}, if br j then pr j.1 else 1 - pr j.1 := by
        let eIdx : Fin 7 ≃ E :=
          { toFun := fun i => ⟨pair i, Finset.mem_image_of_mem pair (Finset.mem_univ i)⟩
            invFun := fun d => (Finset.mem_image.mp d.2).choose
            left_inv := fun i => hpair_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem pair (Finset.mem_univ i))).choose_spec.2)
            right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
        rw [← Equiv.prod_comp eIdx, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        have hj0_val : prob (p0 (eIdx j0).1) (eE b (eIdx j0)) = 1 := by
          have hv : eE b (eIdx j0) = false := by
            change eE.symm (eE b) j0 = false; rw [eE.symm_apply_apply]; simp [b, eS]
          change prob (p0 (pair j0)) (eE b (eIdx j0)) = 1
          rw [hv]; simp [p0, prob]
        rw [hj0_val, one_mul, ← Finset.prod_coe_sort (Finset.univ.erase j0)]
        let eEr : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
          { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _
        have hv : eE b (eIdx j) = br ⟨j, hj⟩ := by
          change eE.symm (eE b) j = br ⟨j, hj⟩
          rw [eE.symm_apply_apply]; simp [b, eS, hj]
        change prob (p0 (pair j)) (eE b (eIdx j)) = _
        rw [hv]; simp only [p0, Function.update_of_ne (fun h => hj (hpair_inj h))]
        cases br ⟨j, hj⟩ <;> simp [prob, pr]
      let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else p0 d
      have hpure : avg qB (fun z => unanimous t7 T5 bl z) =
          ∏ i ∈ T5, if bl then (if g i (b (i + 6)) (b i) then (1 : ℝ) else 0)
                          else (if g i (b (i + 6)) (b i) then (0 : ℝ) else 1) := by
        have hc : ∀ z : Outcome 7, 0 < mass qB z → z = base b := by
          intro z hz; funext d
          by_cases hd : d ∈ E
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
            have hb_eq : base b (pair i) = b i := by
              dsimp only [base]; rw [dif_pos ⟨i, rfl⟩]; congr 1
              exact hpair_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, pair j = pair i))
            rw [hb_eq]
            have hs := support.mp hz (pair i); dsimp only [qB] at hs; rw [dif_pos hd] at hs
            have hv : eE b ⟨pair i, hd⟩ = b i := congrFun (eE.left_inv b) i
            rw [hv] at hs
            cases h1 : b i <;> cases h2 : z (pair i) <;> simp [h1, h2, prob] at hs ⊢
          · have hb_out : base b d = z0 d := by
              dsimp only [base]; rw [dif_neg fun ⟨i, hi⟩ => hd (hi ▸ Finset.mem_image_of_mem pair (Finset.mem_univ i))]
            rw [hb_out]
            have hne_j0 : d ≠ pair j0 := fun h => hd (h ▸ Finset.mem_image_of_mem pair (Finset.mem_univ j0))
            have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
            simp only [p0, Function.update_of_ne hne_j0] at hs
            have hdead : d ∉ live q7 := fun hl => hd (hlive7 hl); rw [mem_live] at hdead; push Not at hdead
            rcases (q7 d).property.1.eq_or_lt with h0 | h0
            · have h0' : z0 d = false := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
              have h' : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
              rw [h', h0']
            · have h1 : (q7 d : ℝ) = 1 := le_antisymm (q7 d).property.2 (hdead h0)
              have h0' : z0 d = true := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
              have h' : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
              rw [h', h0']
        change ∑ z, mass qB z * unanimous t7 T5 bl z = _
        have hsum : ∑ z, mass qB z * unanimous t7 T5 bl z =
            ∑ z, mass qB z * unanimous t7 T5 bl (base b) :=
          Finset.sum_congr rfl fun z _ => by
            rcases (mass_good qB z).eq_or_lt with h0 | hp'
            · rw [← h0, zero_mul, zero_mul]
            · rw [hc z hp']
        rw [hsum, ← Finset.sum_mul, show ∑ z, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
        unfold unanimous; apply Finset.prod_congr rfl; intro i _
        have heq_s : (fun d : SeenDie 7 i => base b d.val) =
            (fun d : SeenDie 7 i => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) := by
          funext d; dsimp only [base]; split_ifs with h
          · have hne : i + 6 ≠ i := by fin_cases i <;> decide
            rcases hinc i h.choose ((Exists.choose_spec h).symm ▸ d.property) with h6 | h0
            · rw [h6]; simp
            · rw [h0]; simp
          · rfl
        have hfv : (t7 i fun d => base b d.val : ℝ) = if g i (b (i + 6)) (b i) then 1 else 0 := by
          rw [heq_s]
          rcases ht7.2 i (fun d => base (Function.update (Function.update (fun _ => false) (i + 6) (b (i + 6))) i (b i)) d.val) with h0 | h1
          · simp [g, h0]
          · simp [g, h1]
        change face bl (t7 i fun d => base b d.val) = _
        cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfv]
        all_goals split_ifs <;> norm_num
      rw [hmu, hpure]; rfl
    have hnot_j0 (i : Fin 7) (hi : i ∈ T5) : i ≠ j0 ∧ i + 6 ≠ j0 := by
      simp only [T5, Finset.mem_sdiff, Finset.mem_univ, true_and, pair, Finset.mem_insert, Finset.mem_singleton] at hi
      push Not at hi
      refine ⟨hi.1, fun h => hi.2 ?_⟩
      revert h; fin_cases i <;> fin_cases j0 <;> decide
    have hfac (bl : Bool) :
        avg q7 (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) ≤
        prob (q7 (pair j0)) (if bl then !fl else fl) * col p0 t7 T5 bl := by
      rw [hHT_eq bl, hcol_T5 bl, Finset.mul_sum]
      let eS : (Bool × ({j : Fin 7 // j ≠ j0} → Bool)) ≃ (Fin 7 → Bool) :=
        { toFun := fun ⟨x, br⟩ j => if h : j = j0 then x else br ⟨j, h⟩
          invFun := fun b => (b j0, fun j => b j.1)
          left_inv := fun ⟨x, br⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
          right_inv := fun b => funext fun j => by by_cases h : j = j0 <;> simp [h] }
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro br _
      have hmu_sp (x : Bool) :
          (∏ i : Fin 7, if eS (x, br) i then pr i else 1 - pr i) =
          prob (q7 (pair j0)) x * ∏ j : {j : Fin 7 // j ≠ j0}, if br j then pr j.1 else 1 - pr j.1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        congr 1
        · cases x <;> simp [eS, prob, pr]
        · rw [← Finset.prod_coe_sort (Finset.univ.erase j0)]
          let eEr : {j : Fin 7 // j ≠ j0} ≃ ↥(Finset.univ.erase j0) :=
            { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
              invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [← Equiv.prod_comp eEr]; apply Finset.prod_congr rfl; intro ⟨j, hj⟩ _; simp [eEr, eS, hj]
      have hprod_le (x : Bool) :
          (∏ i : Fin 7, if bl then (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (1 : ℝ) else 0)
                              else (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (0 : ℝ) else 1)) ≤
          if x = (if bl then !fl else fl) then
            ∏ i ∈ T5, if bl then (if g i (if h : i + 6 = j0 then false else br ⟨i + 6, h⟩) (if h : i = j0 then false else br ⟨i, h⟩) then (1 : ℝ) else 0)
                            else (if g i (if h : i + 6 = j0 then false else br ⟨i + 6, h⟩) (if h : i = j0 then false else br ⟨i, h⟩) then (0 : ℝ) else 1)
          else 0 := by
        by_cases hx : x = (if bl then !fl else fl)
        · rw [if_pos hx]
          have hsub : ∏ i : Fin 7, (if bl then (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (1 : ℝ) else 0)
                                          else (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (0 : ℝ) else 1)) ≤
              ∏ i ∈ T5, (if bl then (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (1 : ℝ) else 0)
                               else (if g i (eS (x, br) (i + 6)) (eS (x, br) i) then (0 : ℝ) else 1)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ T5)]
            exact mul_le_of_le_one_left
              (Finset.prod_nonneg fun _ _ => by cases bl <;> split_ifs <;> norm_num)
              (Finset.prod_le_one (fun _ _ => by cases bl <;> split_ifs <;> norm_num)
                (fun _ _ => by cases bl <;> split_ifs <;> norm_num))
          refine hsub.trans (le_of_eq (Finset.prod_congr rfl fun i hi => ?_))
          obtain ⟨h1, h2⟩ := hnot_j0 i hi
          simp [eS, h1, h2]
        · rw [if_neg hx]
          cases bl
          · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
            by_cases hall : ∀ i : Fin 7, g i (eS (x, br) (i + 6)) (eS (x, br) i) = false
            · exact absurd (by simpa [eS] using hT_dec (eS (x, br)) hall) hx
            · push Not at hall; obtain ⟨i, hi⟩ := hall
              have ht' : g i (eS (x, br) (i + 6)) (eS (x, br) i) = true := Bool.eq_true_of_not_eq_false hi
              exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht'])).le
          · simp only [↓reduceIte] at hx ⊢
            by_cases hall : ∀ i : Fin 7, g i (eS (x, br) (i + 6)) (eS (x, br) i) = true
            · exact absurd (by simpa [eS] using hH_dec (eS (x, br)) hall) hx
            · push Not at hall; obtain ⟨i, hi⟩ := hall
              exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).le
      have hnn (x : Bool) : 0 ≤ ∏ i : Fin 7, if eS (x, br) i then pr i else 1 - pr i :=
        Finset.prod_nonneg fun i _ => by cases eS (x, br) i <;> simp [(hpr i).1, sub_nonneg.mpr (hpr i).2]
      have h1 := mul_le_mul_of_nonneg_left (hprod_le false) (hnn false)
      have h2 := mul_le_mul_of_nonneg_left (hprod_le true) (hnn true)
      apply le_trans (add_le_add h2 h1)
      rw [hmu_sp false,hmu_sp true]
      cases (if bl then !fl else fl) <;> simp [mul_assoc]
    have hH_fac : headPoly q7 t7 ≤ prob (q7 (pair j0)) (!fl) * col p0 t7 T5 true := by
      simpa [headPoly, avg, face] using hfac true
    have hT_fac : tailPoly q7 t7 ≤ prob (q7 (pair j0)) fl * col p0 t7 T5 false := by
      simpa [tailPoly, avg, face] using hfac false
    let r : I := if fl then ⟨1 - (q7 (pair j0) : ℝ), sub_nonneg.mpr (q7 (pair j0)).property.2, sub_le_self _ (q7 (pair j0)).property.1⟩ else q7 (pair j0)
    have hrH : prob (q7 (pair j0)) (!fl) = (r : ℝ) := by cases fl <;> simp [r, prob]
    have hrT : prob (q7 (pair j0)) fl = 1 - (r : ℝ) := by cases fl <;> simp [r, prob]
    rw [hrH] at hH_fac; rw [hrT] at hT_fac
    obtain ⟨u, hu⟩ := equalize_many a r k 1
    have h1H : (a : ℝ) ^ k * headPoly q7 t7 ≤ (u : ℝ) ^ (k + 1) * col p0 t7 T5 true := by
      calc (a : ℝ) ^ k * headPoly q7 t7
          ≤ (a : ℝ) ^ k * ((r : ℝ) * col p0 t7 T5 true) := mul_le_mul_of_nonneg_left hH_fac (pow_nonneg a.property.1 k)
        _ = ((a : ℝ) ^ k * (r : ℝ)) * col p0 t7 T5 true := by ring
        _ ≤ (u : ℝ) ^ (k + 1) * col p0 t7 T5 true := mul_le_mul_of_nonneg_right (by simpa [prob] using hu true) (col_nn _ _ _ _)
    have h1T : (1 - (a : ℝ)) ^ k * tailPoly q7 t7 ≤ (1 - (u : ℝ)) ^ (k + 1) * col p0 t7 T5 false := by
      calc (1 - (a : ℝ)) ^ k * tailPoly q7 t7
          ≤ (1 - (a : ℝ)) ^ k * ((1 - (r : ℝ)) * col p0 t7 T5 false) :=
            mul_le_mul_of_nonneg_left hT_fac (pow_nonneg (sub_nonneg.mpr a.property.2) k)
        _ = ((1 - (a : ℝ)) ^ k * (1 - (r : ℝ))) * col p0 t7 T5 false := by ring
        _ ≤ (1 - (u : ℝ)) ^ (k + 1) * col p0 t7 T5 false := mul_le_mul_of_nonneg_right (by simpa [prob] using hu false) (col_nn _ _ _ _)
    -- Embed `(p0, t7, T5)` into `n = 5 + 2*(k+1)` players and apply `SevenEdge5.five_liveIn_ge_eight`!
    let emb : Fin 7 ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let B : Finset (Fin n) := T5.map emb
    have hB5 : B.card = 5 := by rw [Finset.card_map, hT5_card]
    let liftD (d : Die 7) : Die n := ⟨d.val.map emb, by rw [Finset.card_map]; exact d.property⟩
    have hlift_inj : Function.Injective liftD := fun d1 d2 h => Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
    let qn' : Die n → I := fun d => if h : ∃ d7 : Die 7, liftD d7 = d then p0 h.choose else 0
    have hqn_lift (d7 : Die 7) : qn' (liftD d7) = p0 d7 := by
      dsimp only [qn']; rw [dif_pos ⟨d7, rfl⟩]; congr 1
      exact hlift_inj (Exists.choose_spec (⟨d7, rfl⟩ : ∃ x, liftD x = liftD d7))
    have hlive_B : (liveIn qn' B).card ≤ 6 := by
      have hsub : liveIn qn' B ⊆ (E.erase (pair j0)).map ⟨liftD, hlift_inj⟩ := by
        intro d hd
        obtain ⟨hl, _⟩ := Finset.mem_filter.mp hd
        rw [mem_live] at hl
        by_cases hex : ∃ d7 : Die 7, liftD d7 = d
        · obtain ⟨d7, rfl⟩ := hex
          rw [hqn_lift] at hl
          have hne : d7 ≠ pair j0 := fun h => by rw [h] at hl; simp [p0] at hl
          have hd7E : d7 ∈ E := hlive7 (by
            rw [mem_live]; simpa [p0, Function.update_of_ne hne] using hl)
          exact Finset.mem_map.mpr ⟨d7, Finset.mem_erase.mpr ⟨hne, hd7E⟩, rfl⟩
        · dsimp only [qn'] at hl; rw [dif_neg hex] at hl; norm_num at hl
      have hcard : ((E.erase (pair j0)).map ⟨liftD, hlift_inj⟩).card = 6 := by
        rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_image_of_mem pair (Finset.mem_univ j0)),
            Finset.card_image_of_injective _ hpair_inj]; simp
      exact (Finset.card_le_card hsub).trans hcard.le
    let tn' : Table n := fun x s =>
      if hx : x.val < 7 then
        let i : Fin 7 := ⟨x.val, hx⟩
        t7 i (fun d7 => s ⟨liftD d7.val, by simp only [liftD, Finset.mem_map]; exact ⟨i, d7.property, rfl⟩⟩)
      else 0
    have hcol_B (bl : Bool) : col qn' tn' B bl = col p0 t7 T5 bl := by
      let embD : Die 7 ↪ Die n := ⟨liftD, hlift_inj⟩
      let En : Finset (Die n) := (Finset.univ : Finset (Die 7)).map embD
      have hmemD (d7 : Die 7) : liftD d7 ∈ En := Finset.mem_map.mpr ⟨d7, Finset.mem_univ d7, rfl⟩
      rw [col, col, avg_eq_sum_over_edges En qn']
      let eEn : (Outcome 7) ≃ (En → Bool) :=
        { toFun := fun z d => z (Finset.mem_map.mp d.2).choose
          invFun := fun b d7 => b ⟨liftD d7, hmemD d7⟩
          left_inv := fun z => funext fun d7 => by
            dsimp only; congr 1
            exact hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
          right_inv := fun b => funext fun ⟨d, hd⟩ => by
            dsimp only; congr 1; exact Subtype.ext (Finset.mem_map.mp hd).choose_spec.2 }
      rw [← Equiv.sum_comp eEn]
      change ∑ b : Outcome 7, _ = ∑ z : Outcome 7, mass p0 z * unanimous t7 T5 bl z
      apply Finset.sum_congr rfl; intro b _
      have hmu : (∏ d : En, prob (qn' d.1) (eEn b d)) = mass p0 b := by
        let eIdx : Die 7 ≃ En :=
          { toFun := fun d7 => ⟨liftD d7, hmemD d7⟩
            invFun := fun d => (Finset.mem_map.mp d.2).choose
            left_inv := fun d7 => hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
            right_inv := fun d => Subtype.ext (Finset.mem_map.mp d.2).choose_spec.2 }
        rw [← Equiv.prod_comp eIdx]; unfold mass
        apply Finset.prod_congr rfl; intro d7 _
        have hv : eEn b (eIdx d7) = b d7 := congrFun (eEn.left_inv b) d7
        change prob (qn' (liftD d7)) (eEn b (eIdx d7)) = prob (p0 d7) (b d7)
        rw [hqn_lift, hv]
      let qB : Die n → I := fun d => if h : d ∈ En then (if eEn b ⟨d, h⟩ then 1 else 0) else qn' d
      have havg_b : avg qB (fun z => unanimous tn' B bl z) = unanimous t7 T5 bl b := by
        have hsupp : ∀ z : Outcome n, 0 < mass qB z → ∀ d7 : Die 7, z (liftD d7) = b d7 := by
          intro z hz d7
          have hmem : liftD d7 ∈ En := hmemD d7
          have hs := support.mp hz (liftD d7)
          dsimp only [qB] at hs; rw [dif_pos hmem] at hs
          have hv : eEn b ⟨liftD d7, hmem⟩ = b d7 := congrFun (eEn.left_inv b) d7
          rw [hv] at hs
          cases h1 : b d7 <;> cases h2 : z (liftD d7) <;> simp [h1, h2, prob] at hs ⊢
        change ∑ z : Outcome n, mass qB z * unanimous tn' B bl z = _
        have hsum : ∑ z : Outcome n, mass qB z * unanimous tn' B bl z =
            ∑ z : Outcome n, mass qB z * unanimous t7 T5 bl b := by
          apply Finset.sum_congr rfl; intro z _
          rcases (mass_good qB z).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · congr 1; unfold unanimous; dsimp only [B]; rw [Finset.prod_map]
            apply Finset.prod_congr rfl; intro i _
            apply congrArg (face bl); dsimp only [tn', emb, Function.Embedding.coeFn_mk]; rw [dif_pos (show (emb i).val < 7 from i.isLt)]
            apply congrArg (t7 i); funext d7; exact hsupp z hpos d7.val
        rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome n, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      rw [hmu, havg_b]
    have hfpB : floorPay qn' tn' B (k + 1) u ≤ w := by
      by_contra! hgt
      have h8 := (five_liveIn_ge_eight ho (by omega) qn' tn' (by omega) hB5 u hw hgt).2.2
      omega
    have hEq : min ((u : ℝ) ^ (k + 1) * col p0 t7 T5 true) ((1 - (u : ℝ)) ^ (k + 1) * col p0 t7 T5 false) =
        floorPay qn' tn' B (k + 1) u := by
      simp only [floorPay, hcol_B]
    exact (min_le_min h1H h1T).trans (hEq.le.trans hfpB)
  -- Helper: if vertex `i0` ignores edge `j0 ∈ {i0 + 6, i0}`, average out `pair j0` on the other endpoint →
  -- a 7-player profile with `≤ 6` edges, hence a degree-1 leaf → `leaf_peel` → `five_liveIn_ge_eight`!
  have hkill_ign (i0 k0 j0 : Fin 7) (hik : i0 ≠ k0) (hpj : (pair j0).val = {i0, k0})
      (hign : ∀ z : Fin 7 → Bool,
        g i0 (Function.update z j0 false (i0 + 6)) (Function.update z j0 false i0) =
        g i0 (Function.update z j0 true (i0 + 6)) (Function.update z j0 true i0)) :
      min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) ≤ w := by
    -- Build `(q', t')` on `Fin 7` with `q' (pair j0) = 0` by averaging `t7 k0` over `pair j0`!
    let q' : Die 7 → I := Function.update q7 (pair j0) 0
    let t' : Table 7 := fun i s =>
      if h : i = k0 then
        ⟨(1 - pr j0) * (t7 i (fun d => if d.val = pair j0 then false else s d) : ℝ) +
          pr j0 * (t7 i (fun d => if d.val = pair j0 then true else s d) : ℝ),
         by have h0 := (t7 i (fun d => if d.val = pair j0 then false else s d)).property
            have h1 := (t7 i (fun d => if d.val = pair j0 then true else s d)).property
            have hp0 := hpr j0; nlinarith [h0.1, h1.1, hp0.1, hp0.2],
         by have h0 := (t7 i (fun d => if d.val = pair j0 then false else s d)).property
            have h1 := (t7 i (fun d => if d.val = pair j0 then true else s d)).property
            have hp0 := hpr j0; nlinarith [h0.2, h1.2, hp0.1, hp0.2]⟩
      else if h2 : i = i0 then
        t7 i (fun d => if d.val = pair j0 then false else s d)
      else t7 i s
    -- Check `avg q7 (unanimous t7) = avg q' (unanimous t')` for both `bl`!
    have havg_eq (bl : Bool) :
        avg q7 (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
        avg q' (fun z => ∏ i : Fin 7, face bl (t' i fun d => z d.val)) := by
      -- Express both sides by splitting `pair j0` via `avg_split`!
      rw [avg_split q7 (pair j0), avg_split q' (pair j0)]
      have hq'0 : (q' (pair j0) : ℝ) = 0 := by simp [q']
      rw [hq'0, sub_zero, one_mul, zero_mul, add_zero]
      have hpin_eq : pin q' (pair j0) false = pin q7 (pair j0) false := by
        funext d; by_cases hd : d = pair j0
        · subst hd; simp [pin]
        · simp [pin, q', Function.update_of_ne hd]
      have hpinT_eq : pin q7 (pair j0) true = Function.update (pin q7 (pair j0) false) (pair j0) 1 := by
        funext d; by_cases hd : d = pair j0
        · subst hd; simp [pin]
        · simp [pin, Function.update_of_ne hd]
      rw [hpin_eq]
      -- Combine LHS into a single `avg (pin q7 (pair j0) false)` by pushing `pair j0`!
      have hshift (f : Outcome 7 → ℝ) :
          avg (pin q7 (pair j0) true) f =
          avg (pin q7 (pair j0) false) (fun z => f (Function.update z (pair j0) true)) := by
        let sw : Outcome 7 ≃ Outcome 7 :=
          { toFun := fun z => Function.update z (pair j0) (!z (pair j0))
            invFun := fun z => Function.update z (pair j0) (!z (pair j0))
            left_inv := fun z => funext fun d => by by_cases h : d = pair j0 <;> simp [h]
            right_inv := fun z => funext fun d => by by_cases h : d = pair j0 <;> simp [h] }
        unfold avg; rw [← Equiv.sum_comp sw]
        apply Finset.sum_congr rfl; intro z _
        have hmass : mass (pin q7 (pair j0) true) (sw z) = mass (pin q7 (pair j0) false) z := by
          unfold mass; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (pair j0)),
                           ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (pair j0))]
          congr 1
          · cases h : z (pair j0) <;> simp [sw, pin, h]
          · apply Finset.prod_congr rfl; intro d hd
            have hne := (Finset.mem_erase.mp hd).1
            simp [sw, pin, Function.update_of_ne hne]
        rw [hmass]
        rcases (mass_good (pin q7 (pair j0) false) z).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have hzf : z (pair j0) = false := by
            have hs := support.mp hpos (pair j0)
            cases h : z (pair j0) <;> simp [h, pin, prob] at hs ⊢
          have hsw : sw z = Function.update z (pair j0) true := by
            funext d; by_cases h : d = pair j0 <;> simp [sw, h, hzf]
          rw [hsw]
      rw [hshift]
      unfold avg
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      rcases (mass_good (pin q7 (pair j0) false) z).eq_or_lt with h0 | hpos
      · simp only [← h0, zero_mul, mul_zero, add_zero]
      · have hzf : z (pair j0) = false := by
          have hs := support.mp hpos (pair j0)
          cases h : z (pair j0) <;> simp [h, pin, prob] at hs ⊢
        have hz_eq (x : Bool) : (fun d : SeenDie 7 k0 => if d.val = pair j0 then x else z d.val) =
            (fun d : SeenDie 7 k0 => Function.update z (pair j0) x d.val) := by
          funext d; by_cases h : d.val = pair j0 <;> simp [h]
        have hz_f : Function.update z (pair j0) false = z := by
          funext d; by_cases h : d = pair j0 <;> simp [h, hzf]
        -- For every `i ≠ k0`, `t7 i` takes the SAME value on `z` and `Function.update z (pair j0) true`!
        have hother (i : Fin 7) (hi : i ≠ k0) :
            t7 i (fun d => Function.update z (pair j0) true d.val) = t7 i (fun d => z d.val) ∧
            t' i (fun d => z d.val) = t7 i (fun d => z d.val) := by
          by_cases hii : i = i0
          · subst i
            -- On `i0`, `t7 i0` only depends on `E`-coordinates via `g i0`, which ignores `j0`!
            have hsame : ∀ d : SeenDie 7 i0, d.val ∉ E → z d.val = z0 d.val := fun d hd => by
              have hne : d.val ≠ pair j0 := fun h => hd (h ▸ Finset.mem_image_of_mem pair (Finset.mem_univ j0))
              have hs := support.mp hpos d.val; simp only [pin, Function.update_of_ne hne] at hs
              have hdead : d.val ∉ live q7 := fun hl => hd (hlive7 hl); rw [mem_live] at hdead; push Not at hdead
              rcases (q7 d.val).property.1.eq_or_lt with h0 | h0
              · have h0' : z0 d.val = false := by have h' := support.mp hz0 d.val; cases h : z0 d.val <;> simp [h, prob, ← h0] at h' ⊢
                have h' : z d.val = false := by cases h : z d.val <;> simp [h, prob, ← h0] at hs ⊢
                rw [h', h0']
              · have h1 : (q7 d.val : ℝ) = 1 := le_antisymm (q7 d.val).property.2 (hdead h0)
                have h0' : z0 d.val = true := by have h' := support.mp hz0 d.val; cases h : z0 d.val <;> simp [h, prob, h1] at h' ⊢
                have h' : z d.val = true := by cases h : z d.val <;> simp [h, prob, h1] at hs ⊢
                rw [h', h0']
            have hbase_z (x : Bool) :
                (fun d : SeenDie 7 i0 => Function.update z (pair j0) x d.val) =
                (fun d : SeenDie 7 i0 => base (Function.update (Function.update (fun _ => false) (i0 + 6)
                  (Function.update (fun j => z (pair j)) j0 x (i0 + 6))) i0
                  (Function.update (fun j => z (pair j)) j0 x i0)) d.val) := by
              funext d; dsimp only [base]
              by_cases h : ∃ j : Fin 7, pair j = d.val
              · rw [dif_pos h]
                have hne6 : i0 + 6 ≠ i0 := by fin_cases i0 <;> decide
                have hj := hinc i0 h.choose ((Exists.choose_spec h).symm ▸ d.property)
                have hdeq : d.val = pair h.choose := (Exists.choose_spec h).symm
                rcases hj with h6 | h0
                · rw [h6, hdeq, h6]; simp only [Function.update_of_ne hne6, Function.update_self]
                  by_cases he : i0 + 6 = j0
                  · rw [he]; simp
                  · rw [Function.update_of_ne he]; exact Function.update_of_ne (fun h' => he (hpair_inj h')) _ _
                · rw [h0, hdeq, h0]; simp only [Function.update_self]
                  by_cases he : i0 = j0
                  · rw [he]; simp
                  · rw [Function.update_of_ne he]; exact Function.update_of_ne (fun h' => he (hpair_inj h')) _ _
              · rw [dif_neg h]
                have hdE : d.val ∉ E := fun hm => by
                  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; exact h ⟨j, hj⟩
                have hne : d.val ≠ pair j0 := fun hm => h ⟨j0, hm.symm⟩
                rw [Function.update_of_ne hne]; exact hsame d hdE
            have heval_i0 (x : Bool) :
                (t7 i0 fun d => Function.update z (pair j0) x d.val : ℝ) =
                if g i0 (Function.update (fun j => z (pair j)) j0 x (i0 + 6))
                        (Function.update (fun j => z (pair j)) j0 x i0) then 1 else 0 := by
              rw [hbase_z x]
              rcases ht7.2 i0 (fun d => base (Function.update (Function.update (fun _ => false) (i0 + 6)
                  (Function.update (fun j => z (pair j)) j0 x (i0 + 6))) i0
                  (Function.update (fun j => z (pair j)) j0 x i0)) d.val) with h | h <;> simp [g,h]
            have hT_eq_F : t7 i0 (fun d => Function.update z (pair j0) true d.val) =
                t7 i0 (fun d => z d.val) := by
              apply Subtype.ext
              have h := heval_i0 false
              rw [hz_f, hign (fun j => z (pair j))] at h
              exact (heval_i0 true).trans h.symm
            refine ⟨hT_eq_F, ?_⟩
            simp only [t', dif_neg hik, ↓reduceDIte]
            congr 1; funext d; by_cases h : d.val = pair j0 <;> simp [h, hzf]
          · have hnot : i ∉ (pair j0).val := by rw [hpj]; simp [hi, hii]
            have hne_d (d : SeenDie 7 i) : d.val ≠ pair j0 := fun h => hnot (h ▸ d.property)
            refine ⟨congrArg (t7 i) (funext fun d => Function.update_of_ne (hne_d d) true z), ?_⟩
            simp only [t', dif_neg hi, dif_neg hii]
        -- Factor `k0` out of the product on both sides!
        have hprod_eq (y : Outcome 7) (hy : ∀ i ≠ k0, face bl (t7 i fun d => y d.val) = face bl (t7 i fun d => z d.val)) :
            (∏ i : Fin 7, face bl (t7 i fun d => y d.val)) =
            face bl (t7 k0 fun d => y d.val) * ∏ i ∈ Finset.univ.erase k0, face bl (t7 i fun d => z d.val) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
          congr 1; apply Finset.prod_congr rfl; intro i hi
          exact hy i (Finset.mem_erase.mp hi).1
        have hprod_t' : (∏ i : Fin 7, face bl (t' i fun d => z d.val)) =
            face bl (t' k0 fun d => z d.val) * ∏ i ∈ Finset.univ.erase k0, face bl (t7 i fun d => z d.val) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
          congr 1; apply Finset.prod_congr rfl; intro i hi
          rw [(hother i (Finset.mem_erase.mp hi).1).2]
        dsimp only
        rw [hprod_eq z (fun _ _ => rfl),
            hprod_eq (Function.update z (pair j0) true) (fun i hi => by rw [(hother i hi).1]),
            hprod_t']
        have hface_lin :
            prob (q7 (pair j0)) false * face bl (t7 k0 fun d => z d.val) +
            prob (q7 (pair j0)) true * face bl (t7 k0 fun d => Function.update z (pair j0) true d.val) =
            face bl (t' k0 fun d => z d.val) := by
          simp only [t', ↓reduceDIte, hz_eq false, hz_eq true, hz_f]
          cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, prob, pr]
          all_goals ring
        have hcomb :
            prob (q7 (pair j0)) false * (mass (pin q7 (pair j0) false) z * (face bl (t7 k0 fun d => z d.val) * ∏ i ∈ Finset.univ.erase k0, face bl (t7 i fun d => z d.val))) +
            prob (q7 (pair j0)) true * (mass (pin q7 (pair j0) false) z * (face bl (t7 k0 fun d => Function.update z (pair j0) true d.val) * ∏ i ∈ Finset.univ.erase k0, face bl (t7 i fun d => z d.val))) =
            mass (pin q7 (pair j0) false) z * ((prob (q7 (pair j0)) false * face bl (t7 k0 fun d => z d.val) +
              prob (q7 (pair j0)) true * face bl (t7 k0 fun d => Function.update z (pair j0) true d.val)) *
              ∏ i ∈ Finset.univ.erase k0, face bl (t7 i fun d => z d.val)) := by ring
        rw [hface_lin] at hcomb; exact hcomb
    -- Now `(q', t')` has `live q' ⊆ E.erase (pair j0)`, so `|live q'| ≤ 6`, hence `deg(i0) ≤ 1`!
    obtain ⟨qn, tn, Sn, hSn7, hlive_n, hcol_n⟩ := embed7_to_n h7k q' t'
    have hlive_le6 : (liveIn qn Sn).card ≤ 6 := by
      rw [hlive_n]
      have hsub : live q' ⊆ E.erase (pair j0) := by
        intro d hd; rw [mem_live] at hd
        have hne : d ≠ pair j0 := fun h => by rw [h] at hd; simp [q'] at hd
        have hd7 : d ∈ live q7 := by rw [mem_live]; simpa [q', Function.update_of_ne hne] using hd
        exact Finset.mem_erase.mpr ⟨hne, hlive7 hd7⟩
      have hcard : (E.erase (pair j0)).card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem pair (Finset.mem_univ j0)),
            Finset.card_image_of_injective _ hpair_inj]; simp
      exact (Finset.card_le_card hsub).trans hcard.le
    have hfp_n : floorPay qn tn Sn k a ≤ w := by
      by_contra! hgt
      have hhh := (odd_liveIn_ge_of_gt ho (by omega) qn tn (by omega) (m' := 2) (by omega) rfl hw a hgt).1
      have hsum := sum_deg_eq_two_edges qn Sn
      have hex_le1 : ∃ x ∈ Sn, (adjSet qn Sn x).card ≤ 1 := by
        by_contra! hge2
        have h14 : 14 ≤ ∑ x ∈ Sn, (adjSet qn Sn x).card := by
          calc 14 = ∑ _x ∈ Sn, 2 := by rw [Finset.sum_const, hSn7]; norm_num
            _ ≤ ∑ x ∈ Sn, (adjSet qn Sn x).card := Finset.sum_le_sum fun x hx => hge2 x hx
        omega
      obtain ⟨x, hxSn, hx_le1⟩ := hex_le1
      have hx_pos := hhh.deg_pos hxSn
      have hx1 : (adjSet qn Sn x).card = 1 := by omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx1
      have hy_mem : y ∈ adjSet qn Sn x := by rw [hy_eq]; simp
      obtain ⟨hySn, hxy⟩ := mem_adjSet.mp hy_mem
      obtain ⟨u, hu⟩ := leaf_peel (k := k) qn tn hxSn hySn hxy.ne hy_eq a
      let B := Sn \ {x, y}
      have hB5 : B.card = 5 := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ Sn := Finset.insert_subset hxSn (Finset.singleton_subset_iff.mpr hySn)
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        change B.card + ({x, y} : Finset (Fin n)).card = Sn.card at hc
        rw [Finset.card_pair hxy.ne, hSn7] at hc; omega
      have hlive_B : (liveIn qn B).card ≤ 6 := by
        have hsubE : liveIn qn B ⊆ liveIn qn Sn := fun d hd => by
          simp only [liveIn, Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.trans Finset.sdiff_subset⟩
        exact (Finset.card_le_card hsubE).trans hlive_le6
      have h8 := (five_liveIn_ge_eight ho (by omega) qn tn (by omega) hB5 u hw (hgt.trans_le hu)).2.2
      omega
    have hEq : min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) = floorPay qn tn Sn k a := by
      simp only [floorPay, hcol_n, ← havg_eq]; rfl
    exact hEq.le.trans hfp_n
  -- Now finish `C₇` in 3 lines:
  -- 1. If any vertex `i` ignores one of its two incident edges → `hkill_ign`!
  -- 2. Otherwise every `g i` is either `AND` or `OR`!
  -- 3. If some adjacent pair `(i, i+1)` differs (`AND`/`OR` or `OR`/`AND`) → `hkill_pair`!
  -- 4. Otherwise all 7 are `AND` (or all 7 are `OR`) → `SixEdge.c7_aaaaa_bound` + `EightEdgeK3.mul_le_4832_lt`!
  refine hfp_le.trans ?_
  by_cases hign : ∃ i : Fin 7, (∀ y, g i false y = g i true y) ∨ (∀ x, g i x false = g i x true)
  · obtain ⟨i, hi | hi⟩ := hign
    · refine hkill_ign i (i + 6) (i + 6) (by fin_cases i <;> decide) ?_ fun z => ?_
      · simp only [pair]; have : (i + 6) + 1 = i := by fin_cases i <;> decide
        rw [this, Finset.pair_comm]
      · have hne : i ≠ i + 6 := by fin_cases i <;> decide
        simp only [Function.update_self, Function.update_of_ne hne]; exact hi (z i)
    · refine hkill_ign i (i + 1) i (by fin_cases i <;> decide) (by simp [pair]) fun z => ?_
      have hne : i + 6 ≠ i := by fin_cases i <;> decide
      simp only [Function.update_self, Function.update_of_ne hne]; exact hi (z (i + 6))
  · push Not at hign
    have hAO (i : Fin 7) : (∀ x y, g i x y = (x && y)) ∨ (∀ x y, g i x y = (x || y)) := by
      obtain ⟨⟨y0, hy0⟩, ⟨x0, hx0⟩⟩ := hign i
      have h00 : g i false false = false := by
        by_contra h; have ht : g i false false = true := Bool.eq_true_of_not_eq_false h
        exact hy0 ((hg_mono i false false false y0 (fun h' => by cases h') (fun h' => by cases h') ht).trans
          (hg_mono i false true false y0 (fun h' => by cases h') (fun h' => by cases h') ht).symm)
      have h11 : g i true true = true := by
        by_contra h; have hf : g i true true = false := by cases hc : g i true true <;> simp_all
        have ha : g i false y0 = false := by
          cases hc : g i false y0; · rfl
          exact absurd (hg_mono i false true y0 true (fun _ => rfl) (fun _ => rfl) hc) (by simp [hf])
        have hb : g i true y0 = false := by
          cases hc : g i true y0; · rfl
          exact absurd (hg_mono i true true y0 true (fun _ => rfl) (fun _ => rfl) hc) (by simp [hf])
        exact hy0 (ha.trans hb.symm)
      cases h01 : g i false true <;> cases h10 : g i true false
      · left; intro x y; cases x <;> cases y <;> simp [h00, h01, h10, h11]
      · exfalso; cases x0 <;> simp [h00, h01, h10, h11] at hx0
      · exfalso; cases y0 <;> simp [h00, h01, h10, h11] at hy0
      · right; intro x y; cases x <;> cases y <;> simp [h00, h01, h10, h11]
    by_cases hmix : ∃ i : Fin 7, (∀ x y, g i x y = (x && y)) ∧ (∀ x y, g (i + 1) x y = (x || y))
    · obtain ⟨i, hA, hO⟩ := hmix
      refine hkill_pair i false (fun b hb => ?_) (fun b hb => ?_)
      · have := hb i; rw [hA] at this; simp at this; exact this.2
      · have := hb (i + 1); rw [hO, show (i + 1) + 6 = i by fin_cases i <;> decide] at this
        simp at this; exact this.1
    · by_cases hmix2 : ∃ i : Fin 7, (∀ x y, g i x y = (x || y)) ∧ (∀ x y, g (i + 1) x y = (x && y))
      · obtain ⟨i, hO, hA⟩ := hmix2
        refine hkill_pair i false (fun b hb => ?_) (fun b hb => ?_)
        · have := hb (i + 1); rw [hA, show (i + 1) + 6 = i by fin_cases i <;> decide] at this
          simp at this; exact this.1
        · have := hb i; rw [hO] at this; simp at this; exact this.2
      · -- Neither `(AND, OR)` nor `(OR, AND)` occurs anywhere on the 7-cycle → all `AND` or all `OR`!
        have hall_same : (∀ i : Fin 7, ∀ x y, g i x y = (x && y)) ∨ (∀ i : Fin 7, ∀ x y, g i x y = (x || y)) := by
          rcases hAO 0 with h0 | h0
          · left
            have hstep : ∀ i : Fin 7, (∀ x y, g i x y = (x && y)) → ∀ x y, g (i + 1) x y = (x && y) := fun i hi => by
              rcases hAO (i + 1) with h1 | h1
              · exact h1
              · exact (hmix ⟨i, hi, h1⟩).elim
            have h1 := hstep 0 h0; have h2 := hstep 1 h1; have h3 := hstep 2 h2
            have h4 := hstep 3 h3; have h5 := hstep 4 h4; have h6 := hstep 5 h5
            intro i; fin_cases i <;> assumption
          · right
            have hstep : ∀ i : Fin 7, (∀ x y, g i x y = (x || y)) → ∀ x y, g (i + 1) x y = (x || y) := fun i hi => by
              rcases hAO (i + 1) with h1 | h1
              · exact (hmix2 ⟨i, hi, h1⟩).elim
              · exact h1
            have h1 := hstep 0 h0; have h2 := hstep 1 h1; have h3 := hstep 2 h2
            have h4 := hstep 3 h3; have h5 := hstep 4 h4; have h6 := hstep 5 h5
            intro i; fin_cases i <;> assumption
        have hHT_mul : headPoly q7 t7 * tailPoly q7 t7 ≤ 47 / 10000 := by
          have hH_eq' : headPoly q7 t7 =
              ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (1 : ℝ) else 0 := by
            simpa [headPoly, avg, face] using hHT_eq true
          have hT_eq' : tailPoly q7 t7 =
              ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                ∏ i : Fin 7, if g i (b (i + 6)) (b i) then (0 : ℝ) else 1 := by
            simpa [tailPoly, avg, face] using hHT_eq false
          rw [hH_eq', hT_eq']
          have hand_eval (q : Fin 7 → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) :
              (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then q i else 1 - q i) *
                ∏ i : Fin 7, if b (i + 6) && b i then (1 : ℝ) else 0) *
              (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then q i else 1 - q i) *
                ∏ i : Fin 7, if b (i + 6) && b i then (0 : ℝ) else 1) ≤ 47 / 10000 := by
            have h1 : (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then q i else 1 - q i) *
                ∏ i : Fin 7, if b (i + 6) && b i then (1 : ℝ) else 0) = ∏ i : Fin 7, q i := by
              rw [Finset.sum_eq_single (fun _ => true)]
              · simp
              · intro b _ hb
                have hex : ∃ i : Fin 7, b i = false := by
                  by_contra! h; exact hb (funext fun i => Bool.eq_true_of_not_eq_false (h i))
                obtain ⟨i, hi⟩ := hex
                have hz : (∏ j : Fin 7, if b (j + 6) && b j then (1 : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                rw [hz, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have h2 : (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then q i else 1 - q i) *
                ∏ i : Fin 7, if b (i + 6) && b i then (0 : ℝ) else 1) =
                ∑ z : Fin 7 → Bool, (∏ i : Fin 7, if z i then q i else 1 - q i) *
                  (if (∏ i : Fin 7, if z i && z (i + 1) then (0 : ℝ) else 1) = 1 then 1 else 0) := by
              apply Finset.sum_congr rfl; intro b _; congr 1
              let sh : Fin 7 ≃ Fin 7 :=
                { toFun := fun i => i + 1, invFun := fun i => i + 6,
                  left_inv := fun i => by fin_cases i <;> decide,
                  right_inv := fun i => by fin_cases i <;> decide }
              have hsh : (∏ i : Fin 7, if b (i + 6) && b i then (0 : ℝ) else 1) =
                  ∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1 := by
                rw [← Equiv.prod_comp sh]; apply Finset.prod_congr rfl; intro i _
                simp only [sh, Equiv.coe_fn_mk, show i + 1 + 6 = i by fin_cases i <;> decide]
              rw [hsh]
              by_cases hall : ∀ i : Fin 7, (b i && b (i + 1)) = false
              · have h1' : (∏ i : Fin 7, if b i && b (i + 1) then (0 : ℝ) else 1) = 1 :=
                  Finset.prod_eq_one fun i _ => by simp [hall i]
                rw [h1']; simp
              · push Not at hall; obtain ⟨i, hi⟩ := hall
                have ht' : (b i && b (i + 1)) = true := Bool.eq_true_of_not_eq_false hi
                have h0' : (∏ j : Fin 7, if b j && b (j + 1) then (0 : ℝ) else 1) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ht'])
                rw [h0']; simp
            rw [h1, h2]; exact c7_aaaaa_bound q hq
          rcases hall_same with hallA | hallO
          · simp_rw [hallA]; exact hand_eval pr hpr
          · simp_rw [hallO]
            let flE : (Fin 7 → Bool) ≃ (Fin 7 → Bool) :=
              { toFun := fun b i => !b i, invFun := fun b i => !b i,
                left_inv := fun b => funext fun i => Bool.not_not _,
                right_inv := fun b => funext fun i => Bool.not_not _ }
            let pr' : Fin 7 → ℝ := fun i => 1 - pr i
            have hpr' : ∀ i, pr' i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
              ⟨sub_nonneg.mpr (hpr i).2, sub_le_self _ (hpr i).1⟩
            have hs1 : (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                ∏ i : Fin 7, if b (i + 6) || b i then (1 : ℝ) else 0) =
                ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr' i else 1 - pr' i) *
                  ∏ i : Fin 7, if b (i + 6) && b i then (0 : ℝ) else 1 := by
              rw [← Equiv.sum_comp flE]; apply Finset.sum_congr rfl; intro b _
              congr 1
              · apply Finset.prod_congr rfl; intro i _; simp only [flE, Equiv.coe_fn_mk, pr']; by_cases h1 : b i = true <;> simp [h1]
              · apply Finset.prod_congr rfl; intro i _; simp only [flE, Equiv.coe_fn_mk]
                by_cases h1 : b (i + 6) = true <;> by_cases h2 : b i = true <;> simp [h1, h2]
            have hs2 : (∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr i else 1 - pr i) *
                ∏ i : Fin 7, if b (i + 6) || b i then (0 : ℝ) else 1) =
                ∑ b : Fin 7 → Bool, (∏ i : Fin 7, if b i then pr' i else 1 - pr' i) *
                  ∏ i : Fin 7, if b (i + 6) && b i then (1 : ℝ) else 0 := by
              rw [← Equiv.sum_comp flE]; apply Finset.sum_congr rfl; intro b _
              congr 1
              · apply Finset.prod_congr rfl; intro i _; simp only [flE, Equiv.coe_fn_mk, pr']; by_cases h1 : b i = true <;> simp [h1]
              · apply Finset.prod_congr rfl; intro i _; simp only [flE, Equiv.coe_fn_mk]
                by_cases h1 : b (i + 6) = true <;> by_cases h2 : b i = true <;> simp [h1, h2]
            rw [hs1, hs2, mul_comm]; exact hand_eval pr' hpr'
        have hH_nn : 0 ≤ headPoly q7 t7 := by
          simpa only [col, avg, unanimous, headPoly, face, ↓reduceIte] using col_nn q7 t7 Finset.univ true
        have hT_nn : 0 ≤ tailPoly q7 t7 := by
          simpa only [col, avg, unanimous, tailPoly, face, Bool.false_eq_true, ↓reduceIte] using col_nn q7 t7 Finset.univ false
        exact (mul_le_4832_lt hmk hw hH_nn hT_nn (hHT_mul.trans (by norm_num))).le

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
