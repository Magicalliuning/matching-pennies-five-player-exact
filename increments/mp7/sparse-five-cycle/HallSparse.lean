import Orphan

/-! Hall-violation exclusion and odd sparsity classification for arbitrary
odd player counts n = 2m + 3 and arbitrary detached-pair counts k. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.HallSparse
open BinaryReduction BinaryReduction.Rigidity SignedPair Information
noncomputable section

def liveIn {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Finset (Die n) :=
  (live p).filter fun d => d.val ⊆ S

def Adj {n : ℕ} (p : Die n → I) (i j : Fin n) : Prop :=
  ∃ d ∈ live p, i ∈ d.val ∧ j ∈ d.val ∧ i ≠ j

def adjSet {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  by
    classical
    exact S.filter fun j => Adj p i j

lemma mem_adjSet {n : ℕ} {p : Die n → I} {S : Finset (Fin n)} {i j : Fin n} :
    j ∈ adjSet p S i ↔ j ∈ S ∧ Adj p i j := by
  classical
  simp [adjSet]

lemma die_pair_eq {n : ℕ} {d : Die n} {i j : Fin n}
    (hi : i ∈ d.val) (hj : j ∈ d.val) (hij : i ≠ j) :
    d.val = {i, j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [d.property, Finset.card_pair hij]

lemma die_inj_pair {n : ℕ} {d e : Die n} {i j : Fin n}
    (hi : i ∈ d.val) (hj : j ∈ d.val) (hi' : i ∈ e.val) (hj' : j ∈ e.val) (hij : i ≠ j) :
    d = e :=
  Subtype.ext ((die_pair_eq hi hj hij).trans (die_pair_eq hi' hj' hij).symm)

lemma Adj.symm {n : ℕ} {p : Die n → I} {i j : Fin n} (h : Adj p i j) : Adj p j i := by
  obtain ⟨d, hd, hi, hj, hij⟩ := h
  exact ⟨d, hd, hj, hi, hij.symm⟩

lemma Adj.ne {n : ℕ} {p : Die n → I} {i j : Fin n} (h : Adj p i j) : i ≠ j := by
  obtain ⟨_, _, _, _, hij⟩ := h
  exact hij

/-- General-n two-sided Finner bound for any subset S. -/
theorem col_sq_le_prod {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :
    (col p t S b) ^ 2 ≤ ∏ i ∈ S, avg p (fun z => face b (t i fun d => z d.val)) := by
  let F : Local n := fun i z => if i ∈ S then face b (t i fun d => z d.val) else 1
  have hF : Valid F := by
    refine ⟨?_, ?_⟩
    · intro i z
      dsimp only [F]
      split
      · exact face_range _ _
      · exact ⟨zero_le_one, le_rfl⟩
    · intro i z u h
      dsimp only [F]
      split
      · congr 2
        funext d
        exact h d.val d.property
      · rfl
  have h1 (z : Outcome n) : (∏ i, F i z) = unanimous t S b z := by
    unfold F unanimous
    rw [← Finset.prod_filter]
    simp
  have h2 (i : Fin n) : avg p (F i) =
      if i ∈ S then avg p (fun z => face b (t i fun d => z d.val)) else 1 := by
    by_cases hi : i ∈ S <;> simp [F, hi, avg_one]
  have h := finite_upper hF p
  unfold Upper allProb maxSq at h
  simp only [h1, h2] at h
  rw [← Finset.prod_filter] at h
  simpa [col] using h

lemma avg_face_compl {n : ℕ} (p : Die n → I) (t : Table n) (i : Fin n) :
    avg p (fun z => face false (t i fun d => z d.val)) =
      1 - avg p (fun z => face true (t i fun d => z d.val)) := by
  have he : (fun z : Outcome n => face false (t i fun d => z d.val)) =
      fun z => 1 - face true (t i fun d => z d.val) := by
    funext z; simp [face]
  rw [he]
  unfold avg
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  have h1 : ∑ z, mass p z = 1 := by simpa [avg] using avg_one p
  rw [h1]

lemma avg_face_range {n : ℕ} (p : Die n → I) (t : Table n) (b : Bool) (i : Fin n) :
    avg p (fun z => face b (t i fun d => z d.val)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨avg_nonneg (fun _ => (face_range _ _).1) p, ?_⟩
  have hle : avg p (fun z => face b (t i fun d => z d.val)) ≤ avg p (fun _ => 1) := by
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (face_range _ _).2 (mass_good p z)
  rwa [avg_one] at hle

theorem col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) (S : Finset (Fin n)) :
    col p t S true * col p t S false ≤ (1 / 2 : ℝ) ^ S.card := by
  have hh := mul_le_mul (col_sq_le_prod p t S true) (col_sq_le_prod p t S false)
    (sq_nonneg _) (Finset.prod_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) p)
  rw [← mul_pow, ← Finset.prod_mul_distrib] at hh
  have hl (i : Fin n) (_ : i ∈ S) :
      avg p (fun z => face true (t i fun d => z d.val)) *
      avg p (fun z => face false (t i fun d => z d.val)) ≤ 1 / 4 := by
    rw [avg_face_compl]
    linarith only [sq_nonneg (2 * avg p (fun z => face true (t i fun d => z d.val)) - 1)]
  have hu := hh.trans (Finset.prod_le_prod (fun _ _ =>
    mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) p)
      (avg_nonneg (fun _ => (face_range _ _).1) p)) hl)
  rw [Finset.prod_const] at hu
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (col p t S true * col p t S false) ^ 2 ≤ (1 / 4 : ℝ) ^ S.card := hu
    _ = ((1 / 2 : ℝ) ^ S.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

def ReadsSet {n : ℕ} (A : Finset (Fin n)) (g : Outcome n → ℝ) : Prop :=
  ∀ z u : Outcome n, (∀ d : Die n, (∃ i ∈ A, i ∈ d.val) → z d = u d) → g z = g u

lemma reads_pin_avg {n : ℕ} {A : Finset (Fin n)} {g : Outcome n → ℝ}
    (hg : ReadsSet A g) (p : Die n → I) {d : Die n} (hd : Disjoint A d.val) (b : Bool) :
    avg (pin p d b) g = avg p g := by
  unfold avg
  rw [← finite_integral _ g, ← finite_integral _ g]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun u => hg _ _ ?_
  intro e ⟨i, hiA, hie⟩
  have hne : e ≠ d := fun h => Finset.disjoint_left.mp hd hiA (h ▸ hie)
  simp only [bits, pin, Function.update_of_ne hne]

lemma avg_scale {n : ℕ} (p : Die n → I) (c : ℝ) (g : Outcome n → ℝ) :
    avg p (fun z => c * g z) = c * avg p g := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- Exact independence for a live-independent set I separated from R. -/
theorem indep_avg {n : ℕ} (p : Die n → I) {I R : Finset (Fin n)}
    (hIR : Disjoint I R)
    (hII : ∀ i ∈ I, ∀ j ∈ I, ¬ Adj p i j)
    (hI_R : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj p i r)
    (f : Fin n → Outcome n → ℝ)
    (hf : ∀ i ∈ I, ReadsSet {i} (f i))
    {g : Outcome n → ℝ} (hg : ReadsSet R g) :
    avg p (fun z => (∏ i ∈ I, f i z) * g z) =
      (∏ i ∈ I, avg p (f i)) * avg p g := by
  by_cases h0 : live p = ∅
  · obtain ⟨z, hz⟩ := pure_law h0
    simp only [hz]
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have pin_II (b : Bool) : ∀ i ∈ I, ∀ j ∈ I, ¬ Adj (pin p d b) i j := by
    intro i hi j hj ⟨e, he, hie, hje, hij⟩
    have he' : e ∈ live p := by
      by_cases hed : e = d
      · subst e; cases b <;> simp [pin, mem_live] at he
      · simpa [pin, mem_live, Function.update_of_ne hed] using he
    exact hII i hi j hj ⟨e, he', hie, hje, hij⟩
  have pin_IR (b : Bool) : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj (pin p d b) i r := by
    intro i hi r hr ⟨e, he, hie, hre, hir⟩
    have he' : e ∈ live p := by
      by_cases hed : e = d
      · subst e; cases b <;> simp [pin, mem_live] at he
      · simpa [pin, mem_live, Function.update_of_ne hed] using he
    exact hI_R i hi r hr ⟨e, he', hie, hre, hir⟩
  have hIH (b : Bool) := indep_avg (pin p d b) hIR (pin_II b) (pin_IR b) f hf hg
  rw [avg_split p d]
  rw [hIH false, hIH true]
  by_cases hex : ∃ i ∈ I, i ∈ d.val
  · obtain ⟨i₀, hi₀, hid⟩ := hex
    have hother (j : Fin n) (hj : j ∈ I) (hjne : j ≠ i₀) (b : Bool) :
        avg (pin p d b) (f j) = avg p (f j) := by
      apply reads_pin_avg (hf j hj)
      apply Finset.disjoint_singleton_left.mpr
      intro hjd
      exact hII i₀ hi₀ j hj ⟨d, hd, hid, hjd, hjne.symm⟩
    have hgd (b : Bool) : avg (pin p d b) g = avg p g := by
      apply reads_pin_avg hg
      apply Finset.disjoint_left.mpr
      intro r hr hrd
      have hne : i₀ ≠ r := fun heq => Finset.disjoint_left.mp hIR hi₀ (heq ▸ hr)
      exact hI_R i₀ hi₀ r hr ⟨d, hd, hid, hrd, hne⟩
    have hsplit (b : Bool) :
        ∏ i ∈ I, avg (pin p d b) (f i) =
          avg (pin p d b) (f i₀) * ∏ j ∈ I.erase i₀, avg p (f j) := by
      rw [← Finset.mul_prod_erase I (fun i => avg (pin p d b) (f i)) hi₀]
      congr 1
      exact Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 b
    rw [hsplit false, hsplit true, hgd false, hgd true]
    rw [← Finset.mul_prod_erase I (fun i => avg p (f i)) hi₀, avg_split p d (f i₀)]
    ring
  · push Not at hex
    have hall (i : Fin n) (hi : i ∈ I) (b : Bool) :
        avg (pin p d b) (f i) = avg p (f i) :=
      reads_pin_avg (hf i hi) p (Finset.disjoint_singleton_left.mpr (hex i hi)) b
    have hpf (b : Bool) : ∏ i ∈ I, avg (pin p d b) (f i) = ∏ i ∈ I, avg p (f i) :=
      Finset.prod_congr rfl fun i hi => hall i hi b
    rw [hpf false, hpf true, avg_split p d g]
    ring
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

/-- A Hall violation inside S: an independent set I in live p whose
live neighborhood inside S is contained in a strictly smaller set U. -/
def HasHallViolation {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ (I U : Finset (Fin n)), I ⊆ S ∧ U ⊆ S ∧ Disjoint I U ∧ U.card < I.card ∧
    (∀ i ∈ I, ∀ j ∈ I, ¬ Adj p i j) ∧
    (∀ i ∈ I, ∀ r ∈ S, Adj p i r → r ∈ U)

def HallFree {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ¬ HasHallViolation p S

lemma hall_col_mul_le {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hh : HasHallViolation p S) :
    col p t S true * col p t S false ≤ (1 / 2 : ℝ) ^ (S.card + 1) := by
  obtain ⟨I, U, hIS, hUS, hIU, hcard, hII, hNU⟩ := hh
  let R := S \ (I ∪ U)
  have hIR : Disjoint I R := by
    apply Finset.disjoint_left.mpr
    intro i hi hR
    exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_union_left U hi)
  have hI_R : ∀ i ∈ I, ∀ r ∈ R, ¬ Adj p i r := by
    intro i hi r hr hadj
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right I (hNU i hi r (Finset.mem_sdiff.mp hr).1 hadj))
  have hsub : I ∪ R ⊆ S := Finset.union_subset hIS Finset.sdiff_subset
  have hcol (b : Bool) :
      col p t S b ≤ (∏ i ∈ I, avg p (fun z => face b (t i fun d => z d.val))) * col p t R b := by
    have h1 : col p t S b ≤ col p t (I ∪ R) b := col_mono p t hsub b
    refine h1.trans_eq ?_
    unfold col
    have he (z : Outcome n) : unanimous t (I ∪ R) b z =
        (∏ i ∈ I, face b (t i fun d => z d.val)) * unanimous t R b z := by
      unfold unanimous
      exact Finset.prod_union hIR
    rw [show unanimous t (I ∪ R) b = fun z =>
        (∏ i ∈ I, face b (t i fun d => z d.val)) * unanimous t R b z from funext he]
    apply indep_avg p hIR hII hI_R
    · intro i _ z u hz
      exact congrArg (face b) (congrArg (t i) (funext fun d =>
        hz d.val ⟨i, Finset.mem_singleton_self i, d.property⟩))
    · intro z u hz
      unfold unanimous
      apply Finset.prod_congr rfl
      intro r hr
      exact congrArg (face b) (congrArg (t r) (funext fun d =>
        hz d.val ⟨r, hr, d.property⟩))
  have hprod := mul_le_mul (hcol true) (hcol false) (col_nn p t S false)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => avg_nonneg (fun _ => (face_range _ _).1) p) (col_nn p t R true))
  have hI_bound :
      (∏ i ∈ I, avg p (fun z => face true (t i fun d => z d.val))) *
      (∏ i ∈ I, avg p (fun z => face false (t i fun d => z d.val))) ≤ (1 / 4 : ℝ) ^ I.card := by
    rw [← Finset.prod_mul_distrib]
    have hle (i : Fin n) (_ : i ∈ I) :
        avg p (fun z => face true (t i fun d => z d.val)) *
        avg p (fun z => face false (t i fun d => z d.val)) ≤ 1 / 4 := by
      rw [avg_face_compl]
      linarith only [sq_nonneg (2 * avg p (fun z => face true (t i fun d => z d.val)) - 1)]
    exact (Finset.prod_le_prod (fun _ _ =>
      mul_nonneg (avg_nonneg (fun _ => (face_range _ _).1) p)
        (avg_nonneg (fun _ => (face_range _ _).1) p)) hle).trans_eq (Finset.prod_const _)
  have hR_bound : col p t R true * col p t R false ≤ (1 / 2 : ℝ) ^ R.card := col_mul_le p t R
  have hcard_eq : S.card = I.card + U.card + R.card := by
    have hu : (I ∪ U).card = I.card + U.card := Finset.card_union_of_disjoint hIU
    have hs : R.card + (I ∪ U).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.union_subset hIS hUS)
    omega
  calc
    col p t S true * col p t S false
      ≤ ((∏ i ∈ I, avg p (fun z => face true (t i fun d => z d.val))) *
         (∏ i ∈ I, avg p (fun z => face false (t i fun d => z d.val)))) *
        (col p t R true * col p t R false) := by linarith only [hprod]
    _ ≤ (1 / 4 : ℝ) ^ I.card * (1 / 2 : ℝ) ^ R.card :=
      mul_le_mul hI_bound hR_bound (mul_nonneg (col_nn _ _ _ _) (col_nn _ _ _ _)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (2 * I.card + R.card) := by
      rw [pow_add, pow_mul]
      norm_num
    _ ≤ (1 / 2 : ℝ) ^ (S.card + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem hall_floor_sq_le {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hn : n = S.card + 2 * k) (a : I) (hh : HasHallViolation p S) :
    (floorPay p t S k a) ^ 2 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have ha1 : (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4 := by
    linarith only [sq_nonneg (2 * (a : ℝ) - 1)]
  have hak : (a : ℝ) ^ k * (1 - (a : ℝ)) ^ k ≤ (1 / 4 : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)) ha1 k
  have h1 : floorPay p t S k a ≤ (a : ℝ) ^ k * col p t S true := min_le_left _ _
  have h2 : floorPay p t S k a ≤ (1 - (a : ℝ)) ^ k * col p t S false := min_le_right _ _
  have hf0 : 0 ≤ floorPay p t S k a :=
    le_min (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr a.property.2) k) (col_nn _ _ _ _))
  calc
    (floorPay p t S k a) ^ 2 = floorPay p t S k a * floorPay p t S k a := sq _
    _ ≤ ((a : ℝ) ^ k * col p t S true) * ((1 - (a : ℝ)) ^ k * col p t S false) :=
      mul_le_mul h1 h2 hf0 (mul_nonneg (pow_nonneg a.property.1 k) (col_nn _ _ _ _))
    _ = ((a : ℝ) ^ k * (1 - (a : ℝ)) ^ k) * (col p t S true * col p t S false) := by ring
    _ ≤ (1 / 4 : ℝ) ^ k * (1 / 2 : ℝ) ^ (S.card + 1) :=
      mul_le_mul hak (hall_col_mul_le p t hh)
        (mul_nonneg (col_nn _ _ _ _) (col_nn _ _ _ _)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) := by
      have h4 : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4, ← pow_add]
      congr 1
      omega

/-- Explicit rational lower bound (7/27) * 2^(-m) in groupPairsValues m. -/
theorem seven_twenty_seven_mem (m : ℕ) :
    (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ m ∈ groupPairsValues m := by
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

theorem seven_twenty_seven_le_value {n : ℕ} (ho : Odd n) (hn : 5 ≤ n) :
    (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ value n :=
  main_lower n ho hn (seven_twenty_seven_mem ((n - 3) / 2))

theorem hall_lt_threshold {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I) (hh : HasHallViolation p S) :
    floorPay p t S k a < (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) := by
  obtain ⟨m, rfl⟩ := ho
  have hm : (2 * m + 1 - 3) / 2 = m - 1 := by omega
  rw [hm]
  have hsq : (floorPay p t S k a) ^ 2 < ((7 / 27 : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by
    have h1 := hall_floor_sq_le p t hs a hh
    have h2 : (1 / 2 : ℝ) ^ (2 * m + 1 + 1) = (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by
      rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
      rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 by norm_num, ← pow_add]
      congr 1
      omega
    have h3 : (1 / 16 : ℝ) < (7 / 27 : ℝ) ^ 2 := by norm_num
    have h4 : 0 < ((1 / 2 : ℝ) ^ (m - 1)) ^ 2 := by positivity
    rw [mul_pow]
    linarith only [h1, h2, mul_lt_mul_of_pos_right h3 h4]
  by_contra! hge
  have h0 : 0 ≤ (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by positivity
  linarith only [hsq, pow_le_pow_left₀ h0 hge 2]

theorem hall_lt_value {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I) (hh : HasHallViolation p S) :
    floorPay p t S k a < value n :=
  (hall_lt_threshold ho (by omega) p t hs a hh).trans_le (seven_twenty_seven_le_value ho hn)

theorem hall_free_of_ge {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (a : I)
    (hge : (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) ≤ floorPay p t S k a) :
    HallFree p S :=
  fun hh => (hall_lt_threshold ho hn p t hs a hh).not_ge hge

theorem size_one_lt {n k : ℕ} (ho : Odd n) (hn : 3 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (h1 : S.card = 1) (a : I) :
    floorPay p t S k a < (7 / 27 : ℝ) * (1 / 2 : ℝ) ^ ((n - 3) / 2) := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
  apply hall_lt_threshold ho hn p t hs a
  refine ⟨{v}, ∅, Finset.Subset.refl _, Finset.empty_subset _, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi hj
    exact hadj.ne (hi.trans hj.symm)
  · intro i hi r hr hadj
    simp only [Finset.mem_singleton] at hi hr
    exact (hadj.ne (hi.trans hr.symm)).elim

/-- Handshaking lemma for live edges inside S. -/
lemma sum_deg_eq_two_edges {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) :
    ∑ i ∈ S, (adjSet p S i).card = 2 * (liveIn p S).card := by
  have he (i : Fin n) (hi : i ∈ S) :
      (adjSet p S i).card = ((liveIn p S).filter fun d => i ∈ d.val).card := by
    apply Finset.card_bij (fun j hj => Classical.choose (mem_adjSet.mp hj).2)
    · intro j hj
      have hj' := mem_adjSet.mp hj
      obtain ⟨hd, h1, h2, hne⟩ := Classical.choose_spec hj'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd, ?_⟩, h1⟩
      rw [die_pair_eq h1 h2 hne]
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj'.1)
    · intro j₁ hj₁ j₂ hj₂ hdeq
      have h1' := mem_adjSet.mp hj₁
      have h2' := mem_adjSet.mp hj₂
      obtain ⟨_, a1, b1, n1⟩ := Classical.choose_spec h1'.2
      obtain ⟨_, a2, b2, n2⟩ := Classical.choose_spec h2'.2
      rw [← hdeq] at a2 b2
      have hpair := (die_pair_eq a1 b1 n1).symm.trans (die_pair_eq a2 b2 n2)
      have hm : j₁ ∈ ({i, j₂} : Finset (Fin n)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left n1.symm
    · intro d hd
      obtain ⟨hdS, hid⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdl, hdsub⟩ := Finset.mem_filter.mp hdS
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (show 1 < d.val.card by rw [d.property]; decide) i
      have hjS : j ∈ S := hdsub hj
      have hadj : Adj p i j := ⟨d, hdl, hid, hj, hji.symm⟩
      refine ⟨j, mem_adjSet.mpr ⟨hjS, hadj⟩, ?_⟩
      obtain ⟨_, a1, b1, n1⟩ := Classical.choose_spec hadj
      exact die_inj_pair a1 b1 hid hj n1
  calc
    ∑ i ∈ S, (adjSet p S i).card
      = ∑ i ∈ S, ((liveIn p S).filter fun d => i ∈ d.val).card := Finset.sum_congr rfl he
    _ = ∑ i ∈ S, ∑ d ∈ liveIn p S, (if i ∈ d.val then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.card_filter]
    _ = ∑ d ∈ liveIn p S, ∑ i ∈ S, (if i ∈ d.val then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ liveIn p S, 2 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hsub := (Finset.mem_filter.mp hd).2
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, d.property]
    _ = 2 * (liveIn p S).card := by simp [mul_comm]

/-- Structure of K_3 + m' K_2 inside S under live p. -/
def TriMatch {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = 3 ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Adj p i j) ∧
    (∀ i ∈ T, ∀ j ∈ S \ T, ¬ Adj p i j) ∧
    (∀ x ∈ S \ T, (adjSet p S x).card = 1)

lemma HallFree.deg_pos {n : ℕ} {p : Die n → I} {S : Finset (Fin n)}
    (hh : HallFree p S) {v : Fin n} (hv : v ∈ S) : 1 ≤ (adjSet p S v).card := by
  by_contra! h0
  have he : (adjSet p S v).card = 0 := by omega
  apply hh
  refine ⟨{v}, ∅, Finset.singleton_subset_iff.mpr hv, Finset.empty_subset _, by simp, by simp, ?_, ?_⟩
  · intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi hj
    exact hadj.ne (hi.trans hj.symm)
  · intro i hi r hr hadj
    simp only [Finset.mem_singleton] at hi
    subst i
    have hm : r ∈ adjSet p S v := mem_adjSet.mpr ⟨hr, hadj⟩
    exact ((Finset.card_pos.mpr ⟨r, hm⟩).ne' he).elim

lemma HallFree.no_shared_leaf {n : ℕ} {p : Die n → I} {S : Finset (Fin n)}
    (hh : HallFree p S) {x y v : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (dx : (adjSet p S x).card = 1) (dy : (adjSet p S y).card = 1)
    (hxv : Adj p x v) (hyv : Adj p y v) (hv : v ∈ S) : False := by
  have hx_eq : adjSet p S x = {v} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv, hxv⟩)
    · rw [dx, Finset.card_singleton]
  have hy_eq : adjSet p S y = {v} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hv, hyv⟩)
    · rw [dy, Finset.card_singleton]
  have hnotxy : ¬ Adj p x y := by
    intro h
    have hm : y ∈ adjSet p S x := mem_adjSet.mpr ⟨hy, h⟩
    rw [hx_eq, Finset.mem_singleton] at hm
    exact hyv.ne (hm ▸ rfl)
  apply hh
  refine ⟨{x, y}, {v},
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
    Finset.singleton_subset_iff.mpr hv,
    ?_, by rw [Finset.card_pair hxy, Finset.card_singleton]; omega, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    subst a
    rcases ha with rfl | rfl
    · exact hxv.ne rfl
    · exact hyv.ne rfl
  · intro i hi j hj hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hadj.ne rfl
    · exact hnotxy hadj
    · exact hnotxy hadj.symm
    · exact hadj.ne rfl
  · intro i hi r hr hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with he | he <;> rw [he] at hadj
    · have hm : r ∈ adjSet p S x := mem_adjSet.mpr ⟨hr, hadj⟩
      rwa [hx_eq] at hm
    · have hm : r ∈ adjSet p S y := mem_adjSet.mpr ⟨hr, hadj⟩
      rwa [hy_eq] at hm

/-- For every odd team S of size 2m'+3, Hall-freeness forces at least m'+3 live
edges inside S, and equality forces S to be a triangle plus m' disjoint edges. -/
theorem odd_sparse_classify {n m' : ℕ} (p : Die n → I) (S : Finset (Fin n))
    (hS : S.card = 2 * m' + 3) (hh : HallFree p S)
    (he : (liveIn p S).card ≤ m' + 3) :
    (liveIn p S).card = m' + 3 ∧ TriMatch p S := by
  classical
  let V1 := S.filter fun v => (adjSet p S v).card = 1
  let V2 := S.filter fun v => 2 ≤ (adjSet p S v).card
  have hpart : V1 ∪ V2 = S := by
    ext v
    simp only [Finset.mem_union, V1, V2, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hd := hh.deg_pos hv
      by_cases h1 : (adjSet p S v).card = 1
      · exact .inl ⟨hv, h1⟩
      · exact .inr ⟨hv, by omega⟩
  have hdisj : Disjoint V1 V2 := by
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hsum_card : V1.card + V2.card = 2 * m' + 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, hS]
  have hsum_deg := sum_deg_eq_two_edges p S
  have hlow : V1.card + 2 * V2.card ≤ ∑ v ∈ S, (adjSet p S v).card := by
    have hsplit : ∑ v ∈ S, (adjSet p S v).card =
        ∑ v ∈ V1, (adjSet p S v).card + ∑ v ∈ V2, (adjSet p S v).card := by
      rw [← Finset.sum_union hdisj, hpart]
    rw [hsplit]
    have s1 : ∑ v ∈ V1, (adjSet p S v).card = V1.card := by
      calc
        ∑ v ∈ V1, (adjSet p S v).card = ∑ _v ∈ V1, 1 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = V1.card := by simp
    have s2 : 2 * V2.card ≤ ∑ v ∈ V2, (adjSet p S v).card := by
      calc
        2 * V2.card = ∑ _v ∈ V2, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V2, (adjSet p S v).card :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    omega
  have hV2_le : V2.card ≤ 3 := by omega
  let L := V1.filter fun x => ∃ v ∈ V2, Adj p x v
  let M := V1 \ L
  have hLM_card : L.card + M.card = V1.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hL_le : L.card ≤ V2.card := by
    have hcard_le := Finset.card_le_card_of_injOn
      (f := fun x => if hx : ∃ v ∈ V2, Adj p x v then Classical.choose hx else x)
      (s := L) (t := V2)
      (by
        intro x hx
        have hxl := (Finset.mem_filter.mp hx).2
        simpa [dif_pos hxl] using (Classical.choose_spec hxl).1)
      (by
        intro x₁ hx₁ x₂ hx₂ heq
        have h1f := Finset.mem_filter.mp hx₁
        have h2f := Finset.mem_filter.mp hx₂
        have h1v := Classical.choose_spec h1f.2
        have h2v := Classical.choose_spec h2f.2
        simp only [dif_pos h1f.2, dif_pos h2f.2] at heq
        by_contra hne
        exact hh.no_shared_leaf (Finset.mem_filter.mp h1f.1).1 (Finset.mem_filter.mp h2f.1).1
          hne (Finset.mem_filter.mp h1f.1).2 (Finset.mem_filter.mp h2f.1).2
          h1v.2 (heq ▸ h2v.2) (Finset.mem_filter.mp h1v.1).1)
    exact hcard_le
  -- M is a 1-regular graph, so M.card is even.
  have hM_even : Even M.card := by
    have hM_deg (x : Fin n) (hx : x ∈ M) : ∃ y ∈ M, x ≠ y ∧ Adj p x y := by
      have hxV1 := (Finset.mem_sdiff.mp hx).1
      have hxnotL := (Finset.mem_sdiff.mp hx).2
      have dx := (Finset.mem_filter.mp hxV1).2
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp dx
      have hy_mem : y ∈ adjSet p S x := by rw [hy]; simp
      obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
      have hyV1 : y ∈ V1 := by
        rw [← hpart] at hyS
        rcases Finset.mem_union.mp hyS with h | h
        · exact h
        · exact (hxnotL (Finset.mem_filter.mpr ⟨hxV1, y, h, hxy⟩)).elim
      have dy := (Finset.mem_filter.mp hyV1).2
      have hy_eq : adjSet p S y = {x} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp hxV1).1, hxy.symm⟩)
        · rw [dy, Finset.card_singleton]
      have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨hyV1, fun hyL => by
        obtain ⟨v, hv, hyv⟩ := (Finset.mem_filter.mp hyL).2
        have hvm : v ∈ adjSet p S y := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hv).1, hyv⟩
        rw [hy_eq, Finset.mem_singleton] at hvm
        exact Finset.disjoint_left.mp hdisj hxV1 (hvm ▸ hv)⟩
      exact ⟨y, hyM, hxy.ne, hxy⟩
    let nbr (x : Fin n) : Fin n :=
      if hx : ∃ y ∈ M, x ≠ y ∧ Adj p x y then Classical.choose hx else x
    have hnbr_in {x : Fin n} (hx : x ∈ M) : nbr x ∈ M ∧ x ≠ nbr x ∧ Adj p x (nbr x) := by
      simpa [nbr, dif_pos (hM_deg x hx)] using Classical.choose_spec (hM_deg x hx)
    have hsumM : ∑ x ∈ M, (adjSet p M x).card = 2 * (liveIn p M).card := sum_deg_eq_two_edges p M
    have hdeg1 (x : Fin n) (hx : x ∈ M) : (adjSet p M x).card = 1 := by
      obtain ⟨hyM, _, hadj⟩ := hnbr_in hx
      have hsub : adjSet p M x ⊆ adjSet p S x := by
        intro a ha
        have ha' := mem_adjSet.mp ha
        exact mem_adjSet.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha'.1).1).1, ha'.2⟩
      have hpos : 1 ≤ (adjSet p M x).card :=
        Finset.card_pos.mpr ⟨nbr x, mem_adjSet.mpr ⟨hyM, hadj⟩⟩
      have hle : (adjSet p M x).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      omega
    have h1 : ∑ x ∈ M, (adjSet p M x).card = M.card := by
      calc
        ∑ x ∈ M, (adjSet p M x).card = ∑ _x ∈ M, 1 := Finset.sum_congr rfl hdeg1
        _ = M.card := by simp
    exact ⟨(liveIn p M).card, by omega⟩
  have hL_V2_odd : Odd (L.card + V2.card) := by
    obtain ⟨q, hq⟩ := hM_even
    exact ⟨m' + 1 - q, by omega⟩
  -- Only V2.card = 3 is possible.
  have hV2_card : V2.card = 3 := by
    by_contra hne
    rcases (show V2.card = 0 ∨ V2.card = 1 ∨ V2.card = 2 by omega) with h0 | h1 | h2
    · rw [h0] at hL_le hL_V2_odd
      obtain ⟨q, hq⟩ := hL_V2_odd
      omega
    · have hL0 : L.card = 0 := by
        rw [h1] at hL_le hL_V2_odd
        obtain ⟨q, hq⟩ := hL_V2_odd
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hvV2 : v ∈ V2 := by rw [hv]; simp
      have hsub : adjSet p S v = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        obtain ⟨huS, hadj⟩ := mem_adjSet.mp hu
        rw [← hpart] at huS
        rcases Finset.mem_union.mp huS with hu1 | hu2
        · have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu1, v, hvV2, hadj.symm⟩
          exact (Finset.card_pos.mpr ⟨u, huL⟩).ne' hL0
        · rw [hv, Finset.mem_singleton] at hu2
          exact hadj.ne hu2.symm
      have dv := (Finset.mem_filter.mp hvV2).2
      rw [hsub, Finset.card_empty] at dv
      omega
    · have hL1 : L.card = 1 := by
        rw [h2] at hL_le hL_V2_odd
        obtain ⟨q, hq⟩ := hL_V2_odd
        omega
      obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp hL1
      obtain ⟨u, w, huw, hV2eq⟩ := Finset.card_eq_two.mp h2
      have hxV2 : ∃ v ∈ V2, Adj p x v := (Finset.mem_filter.mp (by rw [hxL]; simp : x ∈ L)).2
      obtain ⟨v₀, hv₀, hxv₀⟩ := hxV2
      rw [hV2eq, Finset.mem_insert, Finset.mem_singleton] at hv₀
      have hbad (a b : Fin n) (hab : a ≠ b) (hV : V2 = {a, b}) (hxb : Adj p x b) : False := by
        have haV2 : a ∈ V2 := by rw [hV]; simp
        have hsub : adjSet p S a ⊆ {b} := by
          intro r hr
          obtain ⟨hrS, har⟩ := mem_adjSet.mp hr
          rw [← hpart] at hrS
          rcases Finset.mem_union.mp hrS with hr1 | hr2
          · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, a, haV2, har.symm⟩
            rw [hxL, Finset.mem_singleton] at hrL
            subst r
            have dx := (Finset.mem_filter.mp (Finset.mem_filter.mp (by rw [hxL]; simp : x ∈ L)).1).2
            have hxe : adjSet p S x = {b} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · exact Finset.singleton_subset_iff.mpr
                  (mem_adjSet.mpr ⟨(Finset.mem_filter.mp (by rw [hV]; simp : b ∈ V2)).1, hxb⟩)
              · rw [dx, Finset.card_singleton]
            have ham : a ∈ adjSet p S x := mem_adjSet.mpr ⟨(Finset.mem_filter.mp haV2).1, har.symm⟩
            rw [hxe, Finset.mem_singleton] at ham
            exact (hab ham).elim
          · rw [hV, Finset.mem_insert, Finset.mem_singleton] at hr2
            exact Finset.mem_singleton.mpr (hr2.resolve_left har.ne.symm)
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b)
        have da := (Finset.mem_filter.mp haV2).2
        omega
      rcases hv₀ with hv_eq | hv_eq
      · rw [hv_eq] at hxv₀
        exact hbad w u huw.symm (by rw [hV2eq, Finset.pair_comm]) hxv₀
      · rw [hv_eq] at hxv₀
        exact hbad u w huw hV2eq hxv₀
  -- Now V2.card = 3 forces exact equality on edge count and degree 2 on V2.
  have he_eq : (liveIn p S).card = m' + 3 := by omega
  have hdeg2 (v : Fin n) (hv : v ∈ V2) : (adjSet p S v).card = 2 := by
    have hsum2 : ∑ x ∈ V2, (adjSet p S x).card = 6 := by
      have s1 : ∑ x ∈ V1, (adjSet p S x).card = V1.card := by
        calc
          ∑ x ∈ V1, (adjSet p S x).card = ∑ _x ∈ V1, 1 :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          _ = V1.card := by simp
      have hsplit : ∑ x ∈ S, (adjSet p S x).card =
          ∑ x ∈ V1, (adjSet p S x).card + ∑ x ∈ V2, (adjSet p S x).card := by
        rw [← Finset.sum_union hdisj, hpart]
      omega
    by_contra hne
    have hgt : 3 ≤ (adjSet p S v).card := by
      have := (Finset.mem_filter.mp hv).2; omega
    have hrest : 2 * (V2.erase v).card ≤ ∑ x ∈ V2.erase v, (adjSet p S x).card := by
      calc
        2 * (V2.erase v).card = ∑ _x ∈ V2.erase v, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ V2.erase v, (adjSet p S x).card :=
          Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    rw [Finset.card_erase_of_mem hv, hV2_card] at hrest
    rw [← Finset.add_sum_erase V2 (fun x => (adjSet p S x).card) hv] at hsum2
    omega
  -- Show L.card = 0 (since L.card = 2 yields a P_5 Hall violation {a, v, b} with N = {u, w}).
  have hL0 : L.card = 0 := by
    have hL_cases : L.card = 0 ∨ L.card = 2 := by
      rw [hV2_card] at hL_le hL_V2_odd
      obtain ⟨q, hq⟩ := hL_V2_odd
      omega
    rcases hL_cases with h0 | h2
    · exact h0
    obtain ⟨a, b, hab, hLeq⟩ := Finset.card_eq_two.mp h2
    have haL : a ∈ L := by rw [hLeq]; simp
    have hbL : b ∈ L := by rw [hLeq]; simp
    obtain ⟨u, huV2, hau⟩ := (Finset.mem_filter.mp haL).2
    obtain ⟨w, hwV2, hbw⟩ := (Finset.mem_filter.mp hbL).2
    have huw : u ≠ w := fun heq =>
      hh.no_shared_leaf (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1 hab
        (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2
        hau (heq ▸ hbw) (Finset.mem_filter.mp huV2).1
    have hrem : (V2.erase u |>.erase w).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hwV2⟩),
        Finset.card_erase_of_mem huV2, hV2_card]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem
    have hv_mem : v ∈ (V2.erase u).erase w := by rw [hv_eq]; simp
    have hvw : v ≠ w := (Finset.mem_erase.mp hv_mem).1
    have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
    have hvV2 : v ∈ V2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).2
    have hV2eq : V2 = {u, v, w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset huV2 (Finset.insert_subset hvV2 (Finset.singleton_subset_iff.mpr hwV2))
      · rw [hV2_card, Finset.card_insert_of_notMem (by simp [hvu.symm, huw]),
          Finset.card_pair hvw]
    have ha_nbr : adjSet p S a = {u} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp huV2).1, hau⟩)
      · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).2, Finset.card_singleton]
    have hb_nbr : adjSet p S b = {w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨(Finset.mem_filter.mp hwV2).1, hbw⟩)
      · rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).2, Finset.card_singleton]
    have hv_sub : adjSet p S v ⊆ {u, w} := by
      intro r hr
      obtain ⟨hrS, hvr⟩ := mem_adjSet.mp hr
      rw [← hpart] at hrS
      rcases Finset.mem_union.mp hrS with hr1 | hr2
      · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, v, hvV2, hvr.symm⟩
        rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hrL
        rcases hrL with hr_eq | hr_eq
        · rw [hr_eq] at hvr
          have hm : v ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, hvr.symm⟩
          rw [ha_nbr, Finset.mem_singleton] at hm
          exact (hvu hm).elim
        · rw [hr_eq] at hvr
          have hm : v ∈ adjSet p S b := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, hvr.symm⟩
          rw [hb_nbr, Finset.mem_singleton] at hm
          exact (hvw hm).elim
      · rw [hV2eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr2
        rcases hr2 with rfl | rfl | rfl
        · simp
        · exact (hvr.ne rfl).elim
        · simp
    have hne_av : a ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ hvV2)
    have hne_bv : b ≠ v := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ hvV2)
    have hne_au : a ≠ u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ huV2)
    have hne_aw : a ≠ w := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp haL).1 (h ▸ hwV2)
    have hne_bu : b ≠ u := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ huV2)
    have hne_bw : b ≠ w := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hbL).1 (h ▸ hwV2)
    have hnav : ¬ Adj p a v := fun h => by
      have hm : v ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, h⟩
      rw [ha_nbr, Finset.mem_singleton] at hm
      exact hvu hm
    have hnab : ¬ Adj p a b := fun h => by
      have hm : b ∈ adjSet p S a := mem_adjSet.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1, h⟩
      rw [ha_nbr, Finset.mem_singleton] at hm
      exact hne_bu hm
    have hnbv : ¬ Adj p b v := fun h => by
      have hm : v ∈ adjSet p S b := mem_adjSet.mpr ⟨(Finset.mem_filter.mp hvV2).1, h⟩
      rw [hb_nbr, Finset.mem_singleton] at hm
      exact hvw hm
    exfalso
    apply hh
    refine ⟨{a, v, b}, {u, w}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_filter.mp (Finset.mem_filter.mp haL).1).1
        (Finset.insert_subset (Finset.mem_filter.mp hvV2).1
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hbL).1).1))
    · exact Finset.insert_subset (Finset.mem_filter.mp huV2).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwV2).1)
    · apply Finset.disjoint_left.mpr
      intro r hr1 hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
      rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl
      · exact hne_au rfl
      · exact hne_aw rfl
      · exact hvu rfl
      · exact hvw rfl
      · exact hne_bu rfl
      · exact hne_bw rfl
    · have hI3 : ({a, v, b} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_av, hab]), Finset.card_pair hne_bv.symm]
      rw [hI3, Finset.card_pair huw]
      omega
    · intro i hi j hj hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact hadj.ne rfl
      · exact hnav hadj
      · exact hnab hadj
      · exact hnav hadj.symm
      · exact hadj.ne rfl
      · exact hnbv hadj.symm
      · exact hnab hadj.symm
      · exact hnbv hadj
      · exact hadj.ne rfl
    · intro i hi r hr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with he_i | he_i | he_i <;> rw [he_i] at hadj
      · have hm : r ∈ adjSet p S a := mem_adjSet.mpr ⟨hr, hadj⟩
        rw [ha_nbr, Finset.mem_singleton] at hm; simp [hm]
      · exact hv_sub (mem_adjSet.mpr ⟨hr, hadj⟩)
      · have hm : r ∈ adjSet p S b := mem_adjSet.mpr ⟨hr, hadj⟩
        rw [hb_nbr, Finset.mem_singleton] at hm; simp [hm]
  -- L = ∅ gives TriMatch with T = V2.
  refine ⟨he_eq, V2, Finset.filter_subset _ _, hV2_card, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hsub : adjSet p S i ⊆ V2.erase i := by
      intro r hr
      obtain ⟨hrS, hir⟩ := mem_adjSet.mp hr
      rw [← hpart] at hrS
      rcases Finset.mem_union.mp hrS with hr1 | hr2
      · have hrL : r ∈ L := Finset.mem_filter.mpr ⟨hr1, i, hi, hir.symm⟩
        exact ((Finset.card_pos.mpr ⟨r, hrL⟩).ne' hL0).elim
      · exact Finset.mem_erase.mpr ⟨hir.ne.symm, hr2⟩
    have heq : adjSet p S i = V2.erase i :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2 i hi, Finset.card_erase_of_mem hi, hV2_card])
    have hm : j ∈ adjSet p S i := by rw [heq]; exact Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    exact (mem_adjSet.mp hm).2
  · intro i hi j hj hadj
    obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
    rw [← hpart, Finset.mem_union] at hjS
    have hj1 : j ∈ V1 := hjS.resolve_right hjn
    have hjL : j ∈ L := Finset.mem_filter.mpr ⟨hj1, i, hi, hadj.symm⟩
    exact (Finset.card_pos.mpr ⟨j, hjL⟩).ne' hL0
  · intro x hx
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    rw [← hpart, Finset.mem_union] at hxS
    exact (Finset.mem_filter.mp (hxS.resolve_right hxn)).2

theorem liveIn_card_ge {n m' : ℕ} (p : Die n → I) (S : Finset (Fin n))
    (hS : S.card = 2 * m' + 3) (hh : HallFree p S) :
    m' + 3 ≤ (liveIn p S).card := by
  by_contra! hlt
  have he := (odd_sparse_classify p S hS hh (by omega)).1
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.HallSparse
