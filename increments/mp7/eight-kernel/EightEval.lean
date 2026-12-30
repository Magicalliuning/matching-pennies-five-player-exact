import EightEdgeWitData
import EightEdgeCerts
import EightSeven

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

lemma lift_bin7_floorPay_le {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (q7 : Die 7 → I) (t7 : Table 7) (hlive7 : (live q7).card ≤ 7)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    min ((a : ℝ) ^ k * headPoly q7 t7) ((1 - (a : ℝ)) ^ k * tailPoly q7 t7) ≤ w := by
  obtain ⟨q, t, S, hS7, hlive_eq, hcol_eq⟩ := embed7_to_n h7k q7 t7
  by_contra! hgt
  have hfp : w < floorPay q t S k a := by
    simpa [floorPay, hcol_eq, headPoly, tailPoly, avg, face] using hgt
  have h8 := (seven_liveIn_ge_eight ho hn q t (by omega) hS7 a hw hfp).2
  omega

def mu8 (p : Fin 8 → ℝ) (z : Fin 8 → Bool) : ℝ :=
  ∏ e : Fin 8, if z e then p e else 1 - p e

def eval8 (p : Fin 8 → ℝ) (f : (Fin 8 → Bool) → Bool) : ℝ :=
  ∑ z : Fin 8 → Bool, mu8 p z * (if f z then 1 else 0)

def mkQ8 (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (e : Fin 8 → Die 7) : Die 7 → I :=
  fun d => if h : ∃ j : Fin 8, e j = d then ⟨p h.choose, hp h.choose⟩ else 0

def mkT8 (e : Fin 8 → Die 7) (g : Fin 7 → (Fin 8 → Bool) → Bool) : Table 7 :=
  fun i s =>
    if g i (fun j => if h : i ∈ (e j).val then s ⟨e j, h⟩ else false) then 1 else 0

lemma prod_seven_bool_H (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (if b0 = true then (1 : ℝ) else 0) * (if b1 = true then 1 else 0) *
    (if b2 = true then 1 else 0) * (if b3 = true then 1 else 0) *
    (if b4 = true then 1 else 0) * (if b5 = true then 1 else 0) *
    (if b6 = true then 1 else 0) =
    if (b0 && b1 && b2 && b3 && b4 && b5 && b6) = true then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp

lemma prod_seven_bool_T (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (if b0 = false then (1 : ℝ) else 0) * (if b1 = false then 1 else 0) *
    (if b2 = false then 1 else 0) * (if b3 = false then 1 else 0) *
    (if b4 = false then 1 else 0) * (if b5 = false then 1 else 0) *
    (if b6 = false then 1 else 0) =
    if ((!b0) && (!b1) && (!b2) && (!b3) && (!b4) && (!b5) && (!b6)) = true then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp

lemma col_mkQ8_mkT8 (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (T : Finset (Fin 7)) (bl : Bool) :
    col (mkQ8 p hp e) (mkT8 e g) T bl =
    ∑ z : Fin 8 → Bool, mu8 p z *
      ∏ i ∈ T, if bl then (if g i z then (1 : ℝ) else 0) else (if g i z then (0 : ℝ) else 1) := by
  classical
  let E : Finset (Die 7) := Finset.univ.image e
  rw [col, avg_eq_sum_over_edges E (mkQ8 p hp e)]
  let eE : (Fin 8 → Bool) ≃ (E → Bool) :=
    { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
      invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
      left_inv := fun b => funext fun j => by
        dsimp only; congr 1
        exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
      right_inv := fun b => funext fun ⟨d, hd⟩ => by
        dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
  rw [← Equiv.sum_comp eE]
  apply Finset.sum_congr rfl; intro b _
  have hmu : (∏ d : E, prob (mkQ8 p hp e d.1) (eE b d)) = mu8 p b := by
    let eIdx : Fin 8 ≃ E :=
      { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        invFun := fun d => (Finset.mem_image.mp d.2).choose
        left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
    rw [← Equiv.prod_comp eIdx]; unfold mu8
    apply Finset.prod_congr rfl; intro j _
    have hv : eE b (eIdx j) = b j := congrFun (eE.left_inv b) j
    have hq : (mkQ8 p hp e (e j) : ℝ) = p j := by
      dsimp only [mkQ8]; rw [dif_pos ⟨j, rfl⟩]; dsimp only
      exact congrArg p (he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ x, e x = e j)))
    change prob (mkQ8 p hp e (e j)) (eE b (eIdx j)) = _
    rw [hv]; cases b j <;> simp [prob, hq]
  let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else mkQ8 p hp e d
  have hpure : avg qB (fun z => unanimous (mkT8 e g) T bl z) =
      ∏ i ∈ T, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1) := by
    have hsupp : ∀ z : Outcome 7, 0 < mass qB z → ∀ j : Fin 8, z (e j) = b j := by
      intro z hz j
      have hmem : e j ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ j)
      have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hmem] at hs
      have hv : eE b ⟨e j, hmem⟩ = b j := congrFun (eE.left_inv b) j
      rw [hv] at hs
      cases h1 : b j <;> cases h2 : z (e j) <;> simp [h1, h2, prob] at hs ⊢
    change ∑ z : Outcome 7, mass qB z * unanimous (mkT8 e g) T bl z = _
    have hsum : ∑ z : Outcome 7, mass qB z * unanimous (mkT8 e g) T bl z =
        ∑ z : Outcome 7, mass qB z * (∏ i ∈ T, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1)) := by
      apply Finset.sum_congr rfl; intro z _
      rcases (mass_good qB z).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1; unfold unanimous; apply Finset.prod_congr rfl; intro i _
        have hg_eq : g i (fun j => if h : i ∈ (e j).val then z (e j) else false) = g i b :=
          hseen i _ _ fun j hj => by rw [dif_pos hj, hsupp z hpos j]
        dsimp only [mkT8]; rw [hg_eq]
        cases bl <;> cases g i b <;> simp [face]
    rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome 7, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
  rw [hmu, hpure]

lemma bin7_to_eval8 (q7 : Die 7 → I) (t7 : Table 7) (ht7 : Admissible t7)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (hlive : live q7 ⊆ Finset.univ.image e) :
    ∃ (g : Fin 7 → (Fin 8 → Bool) → Bool),
      (∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true) ∧
      (∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z') ∧
      headPoly q7 t7 = eval8 (fun j => (q7 (e j) : ℝ))
        (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) ∧
      tailPoly q7 t7 = eval8 (fun j => (q7 (e j) : ℝ))
        (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
  classical
  let E : Finset (Die 7) := Finset.univ.image e
  obtain ⟨z0, hz0, _⟩ := avg_pos (p := q7) (g := fun _ => 1) (by rw [avg_one]; exact zero_lt_one)
  let base (b : Fin 8 → Bool) : Outcome 7 := fun d =>
    if h : ∃ j : Fin 8, e j = d then b h.choose else z0 d
  have hbase_e (b : Fin 8 → Bool) (j : Fin 8) : base b (e j) = b j := by
    dsimp only [base]; rw [dif_pos ⟨j, rfl⟩]; congr 1
    exact he_inj (Exists.choose_spec (⟨j, rfl⟩ : ∃ x, e x = e j))
  have hbase_out (b : Fin 8 → Bool) (d : Die 7) (hd : d ∉ E) : base b d = z0 d := by
    dsimp only [base]; rw [dif_neg fun ⟨j, hj⟩ => hd (hj ▸ Finset.mem_image_of_mem e (Finset.mem_univ j))]
  let g (i : Fin 7) (b : Fin 8 → Bool) : Bool :=
    decide ((t7 i fun d => base b d.val : ℝ) = 1)
  have hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true := fun i z z' hle h => by
    simp only [g, decide_eq_true_eq] at h ⊢
    have hm := @ht7.1 i (fun d => base z d.val) (fun d => base z' d.val) fun d => by
      dsimp only [base]; split_ifs with hex
      · cases hz : z hex.choose
        · exact Bool.false_le _
        · rw [hle _ hz]
      · exact le_rfl
    exact le_antisymm (t7 i _).property.2 (h ▸ hm)
  have hg_seen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z' := fun i z z' h => by
    dsimp only [g]; congr 1; congr 1; congr 1; apply congrArg (t7 i); funext d
    dsimp only [base]; split_ifs with hex
    · exact h hex.choose ((Exists.choose_spec hex).symm ▸ d.property)
    · rfl
  have hHT (bl : Bool) :
      avg q7 (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
      ∑ b : Fin 8 → Bool, mu8 (fun j => (q7 (e j) : ℝ)) b *
        ∏ i : Fin 7, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1) := by
    rw [avg_eq_sum_over_edges E q7]
    let eE : (Fin 8 → Bool) ≃ (E → Bool) :=
      { toFun := fun b d => b (Finset.mem_image.mp d.2).choose
        invFun := fun b j => b ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
        left_inv := fun b => funext fun j => by
          dsimp only; congr 1
          exact he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext ((Finset.mem_image.mp hd).choose_spec.2) }
    rw [← Equiv.sum_comp eE]
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : E, prob (q7 d.1) (eE b d)) = mu8 (fun j => (q7 (e j) : ℝ)) b := by
      let eIdx : Fin 8 ≃ E :=
        { toFun := fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
          invFun := fun d => (Finset.mem_image.mp d.2).choose
          left_inv := fun j => he_inj ((Finset.mem_image.mp (Finset.mem_image_of_mem e (Finset.mem_univ j))).choose_spec.2)
          right_inv := fun d => Subtype.ext ((Finset.mem_image.mp d.2).choose_spec.2) }
      rw [← Equiv.prod_comp eIdx]; unfold mu8
      apply Finset.prod_congr rfl; intro j _
      have hv : eE b (eIdx j) = b j := congrFun (eE.left_inv b) j
      change prob (q7 (e j)) (eE b (eIdx j)) = _
      rw [hv]; cases b j <;> simp [prob]
    let qB : Die 7 → I := fun d => if h : d ∈ E then (if eE b ⟨d, h⟩ then 1 else 0) else q7 d
    have hpure : avg qB (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
        ∏ i : Fin 7, if bl then (if g i b then (1 : ℝ) else 0) else (if g i b then (0 : ℝ) else 1) := by
      have hc : ∀ z : Outcome 7, 0 < mass qB z → z = base b := by
        intro z hz; funext d
        by_cases hd : d ∈ E
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
          rw [hbase_e b j]
          have hs := support.mp hz (e j); dsimp only [qB] at hs; rw [dif_pos hd] at hs
          have hv : eE b ⟨e j, hd⟩ = b j := congrFun (eE.left_inv b) j
          rw [hv] at hs
          cases h1 : b j <;> cases h2 : z (e j) <;> simp [h1, h2, prob] at hs ⊢
        · rw [hbase_out b d hd]
          have hs := support.mp hz d; dsimp only [qB] at hs; rw [dif_neg hd] at hs
          have hdead : d ∉ live q7 := fun hl => hd (hlive hl); rw [mem_live] at hdead; push Not at hdead
          rcases (q7 d).property.1.eq_or_lt with h0 | h0
          · have h0' : z0 d = false := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, ← h0] at h' ⊢
            have h' : z d = false := by cases h : z d <;> simp [h, prob, ← h0] at hs ⊢
            rw [h', h0']
          · have h1 : (q7 d : ℝ) = 1 := le_antisymm (q7 d).property.2 (hdead h0)
            have h0' : z0 d = true := by have h' := support.mp hz0 d; cases h : z0 d <;> simp [h, prob, h1] at h' ⊢
            have h' : z d = true := by cases h : z d <;> simp [h, prob, h1] at hs ⊢
            rw [h', h0']
      change ∑ z : Outcome 7, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) = _
      have hsum : ∑ z : Outcome 7, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => z d.val)) =
          ∑ z : Outcome 7, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => base b d.val)) :=
        Finset.sum_congr rfl fun z _ => by
          rcases (mass_good qB z).eq_or_lt with h0 | hp'
          · rw [← h0, zero_mul, zero_mul]
          · rw [hc z hp']
      rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome 7, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
      apply Finset.prod_congr rfl; intro i _
      have hfv : (t7 i fun d => base b d.val : ℝ) = if g i b then 1 else 0 := by
        rcases ht7.2 i (fun d => base b d.val) with h0 | h0 <;> simp [g, h0]
      cases bl <;> simp only [face, Bool.false_eq_true, ↓reduceIte, hfv]
      all_goals split_ifs <;> norm_num
    rw [hmu, hpure]
  refine ⟨g, hg_mono, hg_seen, ?_, ?_⟩
  · have h := hHT true; simp only [headPoly, avg, face, ↓reduceIte] at h ⊢
    rw [h]; unfold eval8; apply Finset.sum_congr rfl; intro b _; congr 1
    rw [Fin.prod_univ_seven]; exact prod_seven_bool_H _ _ _ _ _ _ _
  · have h := hHT false; simp only [tailPoly, avg, face, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [h]; unfold eval8; apply Finset.sum_congr rfl; intro b _; congr 1
    rw [Fin.prod_univ_seven]
    have hinv (x : Bool) : (if x = true then (0 : ℝ) else 1) = if x = false then (1 : ℝ) else 0 := by cases x <;> simp
    simp_rw [hinv]; exact prod_seven_bool_T _ _ _ _ _ _ _

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
