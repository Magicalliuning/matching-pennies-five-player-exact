import TriMatch

/-! Universal leaf-pair peeling for arbitrary player counts n and arbitrary
detached-pair counts k, forcing minimum live degree ≥ 2 inside every
5-player witness beating the candidate odd-player value, classifying the
5-edge case as C_5, and reducing 7-player counterexamples to ≥ 7 live edges
or C_5 + K_2. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.LeafPeel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch
noncomputable section

/-- Peeling a degree-1 vertex `a ∈ S` together with its unique live neighbor `b ∈ S`:
the marginal head probability of `a` upper-bounds both unanimity columns even if `b`
has arbitrary live edges to `S \ {a, b}`. -/
lemma leaf_pair_bound {n : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (_hb : b ∈ S) (_hab : a ≠ b)
    (hdeg : adjSet p S a = {b}) :
    let α : I := ⟨avg p (fun z => face true (t a fun d => z d.val)),
      avg_face_range p t true a⟩
    ∀ bl : Bool, col p t S bl ≤ prob α bl * col p t (S \ {a, b}) bl := by
  intro α bl
  let S' := S \ {a, b}
  have haS' : a ∉ S' := by simp [S']
  have hsub : insert a S' ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, S', Finset.mem_sdiff] at hx
    rcases hx with rfl | ⟨hxS, _⟩ <;> assumption
  have hsep : ∀ i ∈ ({a} : Finset (Fin n)), ∀ j ∈ S', ¬ Adj p i j := by
    intro i hi j hj hadj
    simp only [Finset.mem_singleton] at hi
    subst i
    have hm : j ∈ adjSet p S a := mem_adjSet.mpr ⟨(Finset.mem_sdiff.mp hj).1, hadj⟩
    rw [hdeg, Finset.mem_singleton] at hm
    exact (Finset.mem_sdiff.mp hj).2 (by simp [hm])
  have hcol1 : col p t {a} bl = prob α bl := by
    have hun : unanimous t {a} bl = fun z => face bl (t a fun d => z d.val) := by
      funext z; simp [unanimous]
    change avg p (unanimous t {a} bl) = prob α bl
    rw [hun]
    cases bl
    · simp only [prob, Bool.false_eq_true, ↓reduceIte, α]
      exact avg_face_compl p t a
    · simp only [prob, ↓reduceIte, α]
  have hdisj : Disjoint ({a} : Finset (Fin n)) S' := Finset.disjoint_singleton_left.mpr haS'
  have hunion : ({a} : Finset (Fin n)) ∪ S' = insert a S' := Finset.singleton_union a S'
  calc
    col p t S bl ≤ col p t (insert a S') bl := col_mono p t hsub bl
    _ = col p t ({a} ∪ S') bl := by rw [hunion]
    _ = col p t {a} bl * col p t S' bl := col_union_sep p t hdisj hsep bl
    _ = prob α bl * col p t S' bl := by rw [hcol1]

/-- Any leaf `a ∈ S` (degree 1 in `S`) can be peeled with its unique neighbor `b ∈ S`
without lowering `floorPay`, moving from `(S, k)` to `(S \ {a, b}, k + 1)`. -/
theorem leaf_peel {n k : ℕ} (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hdeg : adjSet p S a = {b}) (r : I) :
    ∃ u : I, floorPay p t S k r ≤ floorPay p t (S \ {a, b}) (k + 1) u := by
  let α : I := ⟨avg p (fun z => face true (t a fun d => z d.val)),
    avg_face_range p t true a⟩
  have hbd := leaf_pair_bound p t ha hb hab hdeg
  obtain ⟨u, hu⟩ := equalize r α k
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc
      (r : ℝ) ^ k * col p t S true
        ≤ (r : ℝ) ^ k * ((α : ℝ) * col p t (S \ {a, b}) true) :=
          mul_le_mul_of_nonneg_left (hbd true) (pow_nonneg r.property.1 k)
      _ = ((r : ℝ) ^ k * (α : ℝ)) * col p t (S \ {a, b}) true := by ring
      _ ≤ (u : ℝ) ^ (k + 1) * col p t (S \ {a, b}) true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn _ _ _ _)
  · calc
      (1 - (r : ℝ)) ^ k * col p t S false
        ≤ (1 - (r : ℝ)) ^ k * ((1 - (α : ℝ)) * col p t (S \ {a, b}) false) :=
          mul_le_mul_of_nonneg_left (hbd false) (pow_nonneg (sub_nonneg.mpr r.property.2) k)
      _ = ((1 - (r : ℝ)) ^ k * (1 - (α : ℝ))) * col p t (S \ {a, b}) false := by ring
      _ ≤ (1 - (u : ℝ)) ^ (k + 1) * col p t (S \ {a, b}) false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn _ _ _ _)

/-- Every 5-player subset beating `max groupPairsValues m` (for any odd `n = 5 + 2k ≥ 5`)
is Hall-free, has minimum internal live degree ≥ 2, and therefore has ≥ 5 live internal edges. -/
theorem five_min_deg_ge_two {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ (∀ i ∈ S, 2 ≤ (adjSet p S i).card) ∧ 5 ≤ (liveIn p S).card := by
  have hh : HallFree p S := (odd_liveIn_ge_of_gt ho hn p t hs (m' := 1) (by omega) rfl hw a hgt).1
  have hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card := by
    intro i hi
    have hpos := hh.deg_pos hi
    by_contra! hlt
    have h1 : (adjSet p S i).card = 1 := by omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp h1
    have hj_mem : j ∈ adjSet p S i := by rw [hj_eq]; simp
    obtain ⟨hjS, hij⟩ := mem_adjSet.mp hj_mem
    obtain ⟨u, hu⟩ := leaf_peel p t hi hjS hij.ne hj_eq a
    let S' := S \ {i, j}
    have hS'_card : S'.card = 3 := by
      have hc : S'.card + ({i, j} : Finset (Fin n)).card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hjS))
      rw [Finset.card_pair hij.ne, hS] at hc
      omega
    have hge5 := witness_card_ge_five ho hn p t (S := S') (k := k + 1) (by omega) u hw (hgt.trans_le hu)
    omega
  have hedge : 5 ≤ (liveIn p S).card := by
    have hhand := sum_deg_eq_two_edges p S
    have hsum : 10 ≤ ∑ i ∈ S, (adjSet p S i).card := by
      calc
        10 = ∑ _i ∈ S, 2 := by simp [hS]
        _ ≤ ∑ i ∈ S, (adjSet p S i).card := Finset.sum_le_sum hdeg
    omega
  exact ⟨hh, hdeg, hedge⟩

/-- Predicate stating that the live edges inside `S` form an induced 5-cycle `C_5`. -/
def IsC5 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) : Prop :=
  ∃ e : Fin 5 → Fin n, Function.Injective e ∧
    S = Finset.univ.image e ∧
    ∀ i j : Fin 5, Adj p (e i) (e j) ↔ (j = i + 1 ∨ i = j + 1)

/-- Any 5-vertex graph with minimum degree ≥ 2 and exactly 5 edges is a 5-cycle `C_5`. -/
theorem five_eq_five_is_c5 {n : ℕ} (p : Die n → I) {S : Finset (Fin n)}
    (hS : S.card = 5) (hdeg : ∀ i ∈ S, 2 ≤ (adjSet p S i).card)
    (he : (liveIn p S).card = 5) :
    IsC5 p S := by
  have hhand := sum_deg_eq_two_edges p S
  have hsum : ∑ i ∈ S, (adjSet p S i).card = ∑ _i ∈ S, 2 := by
    simp [hS]; omega
  have hdeg2 : ∀ i ∈ S, (adjSet p S i).card = 2 := by
    intro i hi
    by_contra hne
    have hlt : 2 < (adjSet p S i).card := lt_of_le_of_ne (hdeg i hi) (Ne.symm hne)
    have hgt := Finset.sum_lt_sum hdeg ⟨i, hi, hlt⟩
    linarith only [hsum, hgt]
  have adj_iff_eq {x y z : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : Adj p x y) (hxz : Adj p x z) (hyz : y ≠ z) :
      adjSet p S x = {y, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (mem_adjSet.mpr ⟨hy, hxy⟩)
        (Finset.singleton_subset_iff.mpr (mem_adjSet.mpr ⟨hz, hxz⟩))
    · rw [hdeg2 x hx, Finset.card_pair hyz]
  have other_nbr {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hxy : Adj p x y) :
      ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ Adj p x z ∧ adjSet p S x = {y, z} := by
    have hmem : y ∈ adjSet p S x := mem_adjSet.mpr ⟨hy, hxy⟩
    have hc : ((adjSet p S x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, hdeg2 x hx]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc
    have hz_mem : z ∈ (adjSet p S x).erase y := by rw [hz_eq]; simp
    obtain ⟨hzy, hz_adj⟩ := Finset.mem_erase.mp hz_mem
    obtain ⟨hzS, hxz⟩ := mem_adjSet.mp hz_adj
    exact ⟨z, hzS, hxz.ne.symm, hzy, hxz, adj_iff_eq hx hy hzS hxy hxz hzy.symm⟩
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨v1, v4, hv14, hv0_eq⟩ := Finset.card_eq_two.mp (hdeg2 v0 hv0)
  obtain ⟨hv1S, h01⟩ := mem_adjSet.mp (by rw [hv0_eq]; simp : v1 ∈ adjSet p S v0)
  obtain ⟨hv4S, h04⟩ := mem_adjSet.mp (by rw [hv0_eq]; simp : v4 ∈ adjSet p S v0)
  obtain ⟨v2, hv2S, hv21, hv20, h12, hv1_eq⟩ := other_nbr hv1S hv0 h01.symm
  have hv24 : v2 ≠ v4 := by
    intro h24
    subst v2
    have hsub : {v0, v1, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S (Finset.singleton_subset_iff.mpr hv4S))
    have hc3 : ({v0, v1, v4} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h04.ne]), Finset.card_pair hv14]
    have hrem : (S \ {v0, v1, v4}).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {v0, v1, v4}).card)
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    have hv4_eq := adj_iff_eq hv4S hv0 hv1S h04.symm h12.symm h01.ne
    have hsubx : adjSet p S x ⊆ (S \ {v0, v1, v4}).erase x := by
      intro w hw
      obtain ⟨hwS, hxw⟩ := mem_adjSet.mp hw
      refine Finset.mem_erase.mpr ⟨hxw.ne.symm, Finset.mem_sdiff.mpr ⟨hwS, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hw_eq | hw_eq | hw_eq) <;> rw [hw_eq] at hxw
      · have hm : x ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v4 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv4_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
    have hle := Finset.card_le_card hsubx
    rw [hdeg2 x hxS, Finset.card_erase_of_mem hx, hrem] at hle
    omega
  obtain ⟨v3, hv3S, hv32, hv31, h23, hv2_eq⟩ := other_nbr hv2S hv1S h12.symm
  have hv30 : v3 ≠ v0 := by
    intro h30; subst v3
    have hm : v2 ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hv2S, h23.symm⟩
    rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hv21 h
    · exact hv24 h
  have hv34 : v3 ≠ v4 := by
    intro h34; subst v3
    have hsub : {v0, v1, v2, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S
        (Finset.insert_subset hv2S (Finset.singleton_subset_iff.mpr hv4S)))
    have hc4 : ({v0, v1, v2, v4} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, h04.ne]),
        Finset.card_insert_of_notMem (by simp [hv21.symm, hv14]),
        Finset.card_pair hv24]
    have hrem : (S \ {v0, v1, v2, v4}).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {v0, v1, v2, v4}).card)
    obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hx
    have hv4_eq := adj_iff_eq hv4S hv0 hv2S h04.symm h23.symm hv20.symm
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hdeg2 x hxS]; decide : 0 < (adjSet p S x).card)
    obtain ⟨hwS, hxw⟩ := mem_adjSet.mp hw
    have hwx : w ∉ ({v0, v1, v2, v4} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hw_eq | hw_eq | hw_eq | hw_eq) <;> rw [hw_eq] at hxw
      · have hm : x ∈ adjSet p S v0 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv0_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v2 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
      · have hm : x ∈ adjSet p S v4 := mem_adjSet.mpr ⟨hxS, hxw.symm⟩
        rw [hv4_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hxn (by rcases hm with rfl | rfl <;> simp)
    have hboth : ({x, w} : Finset (Fin n)) ⊆ S \ {v0, v1, v2, v4} :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hwS, hwx⟩))
    have hle := Finset.card_le_card hboth
    rw [Finset.card_pair hxw.ne, hrem] at hle
    omega
  obtain ⟨u, huS, hu4, hu0, h4u, hv4_eq⟩ := other_nbr hv4S hv0 h04.symm
  have hu3 : u = v3 := by
    have hsub : {v0, v1, v2, v3, v4} ⊆ S :=
      Finset.insert_subset hv0 (Finset.insert_subset hv1S
        (Finset.insert_subset hv2S (Finset.insert_subset hv3S
          (Finset.singleton_subset_iff.mpr hv4S))))
    have hc5 : ({v0, v1, v2, v3, v4} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, hv20.symm, hv30.symm, h04.ne]),
        Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv14]),
        Finset.card_insert_of_notMem (by simp [hv32.symm, hv24]),
        Finset.card_pair hv34]
    have hSeq : S = {v0, v1, v2, v3, v4} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hSeq] at huS
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with hu_eq | hu_eq | hu_eq | hu_eq | hu_eq
    · exact (hu0 hu_eq).elim
    · rw [hu_eq] at h4u
      have hm : v4 ∈ adjSet p S v1 := mem_adjSet.mpr ⟨hv4S, h4u.symm⟩
      rw [hv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (h04.ne h.symm).elim
      · exact (hv24 h.symm).elim
    · rw [hu_eq] at h4u
      have hm : v4 ∈ adjSet p S v2 := mem_adjSet.mpr ⟨hv4S, h4u.symm⟩
      rw [hv2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact (hv14 h.symm).elim
      · exact (hv34 h.symm).elim
    · exact hu_eq
    · exact (hu4 hu_eq).elim
  subst u
  have hv3_eq : adjSet p S v3 = {v2, v4} :=
    adj_iff_eq hv3S hv2S hv4S h23.symm h4u.symm hv24
  let e : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [e, h01.ne, h04.ne, h01.ne.symm, h04.ne.symm, hv14.symm,
        hv20.symm, hv21.symm, hv24.symm, hv30.symm, hv31.symm, hv32.symm, hv34.symm]
  have hSeq : S = Finset.univ.image e := by
    apply Finset.eq_of_subset_of_card_le _ (by
      rw [Finset.card_image_of_injective _ he_inj]; simp [hS])
    intro x hx
    have hsub : Finset.univ.image e ⊆ S := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i <;> simp [e, hv0, hv1S, hv2S, hv3S, hv4S]
    have hc : (Finset.univ.image e).card = S.card := by
      rw [Finset.card_image_of_injective _ he_inj]; simp [hS]
    have heq := Finset.eq_of_subset_of_card_le hsub hc.ge
    rwa [heq]
  have he_mem (i : Fin 5) : e i ∈ S := by
    rw [hSeq]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  refine ⟨e, he_inj, hSeq, ?_⟩
  intro i j
  have hiff : Adj p (e i) (e j) ↔ e j ∈ adjSet p S (e i) := by
    rw [mem_adjSet]; exact ⟨fun h => ⟨he_mem j, h⟩, And.right⟩
  rw [hiff]
  fin_cases i <;> fin_cases j <;>
    simp [e, hv0_eq, hv1_eq, hv2_eq, hv3_eq, hv4_eq,
      h01.ne, h04.ne, hv14, hv20, hv21, hv24, hv30, hv31, hv32, hv34,
      h01.ne.symm, h04.ne.symm, hv14.symm, hv20.symm, hv21.symm, hv24.symm,
      hv30.symm, hv31.symm, hv32.symm, hv34.symm]

/-- Any strict 7-player counterexample either has ≥ 7 live edges, or contains an
isolated `K_2` leaving a 5-cycle `C_5` that beats `max groupPairsValues 2` with one detached pair. -/
theorem seven_ge_seven_or_c5 {p : Seven.Bias} {t : Seven.Tab} {w : ℝ}
    (hw : IsGreatest (groupPairsValues 2) w)
    (hgt : w < min (headPoly p t) (tailPoly p t)) :
    7 ≤ (live p).card ∨
    ∃ S : Finset (Fin 7), S.card = 5 ∧ IsC5 p S ∧ ∃ u : I, w < floorPay p t S 1 u := by
  have hfp : floorPay p t Finset.univ 0 0 = min (headPoly p t) (tailPoly p t) := by
    simp [floorPay, col, unanimous, headPoly, tailPoly, avg, face]
  have hh : HallFree p Finset.univ :=
    (odd_global_edges_ge (by decide) (by decide) p t hw hgt).1
  by_cases hmin2 : ∀ i : Fin 7, 2 ≤ (adjSet p Finset.univ i).card
  · left
    have hhand := sum_deg_eq_two_edges p Finset.univ
    have hsum : 14 ≤ ∑ i : Fin 7, (adjSet p Finset.univ i).card := by
      calc
        14 = ∑ _i : Fin 7, 2 := by simp
        _ ≤ ∑ i : Fin 7, (adjSet p Finset.univ i).card := Finset.sum_le_sum fun i _ => hmin2 i
    have heq : liveIn p Finset.univ = live p := by ext d; simp [liveIn]
    rw [heq] at hhand
    omega
  push Not at hmin2
  obtain ⟨a, ha_lt⟩ := hmin2
  have ha_pos := hh.deg_pos (Finset.mem_univ a)
  have ha_deg1 : (adjSet p Finset.univ a).card = 1 := by omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha_deg1
  have hb_mem : b ∈ adjSet p Finset.univ a := by rw [hb_eq]; simp
  obtain ⟨_, hab⟩ := mem_adjSet.mp hb_mem
  obtain ⟨u, hu⟩ := leaf_peel (k := 0) p t (Finset.mem_univ a) (Finset.mem_univ b) hab.ne hb_eq 0
  let S := (Finset.univ : Finset (Fin 7)) \ {a, b}
  have hS5 : S.card = 5 := by
    have hc : S.card + ({a, b} : Finset (Fin 7)).card = (Finset.univ : Finset (Fin 7)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    rw [Finset.card_pair hab.ne] at hc
    simp at hc
    omega
  have hu_gt : w < floorPay p t S 1 u := (hfp.symm ▸ hgt).trans_le hu
  obtain ⟨_, hSdeg, hS5e⟩ := five_min_deg_ge_two (n := 7) (k := 1) (by decide) (by decide)
    p t (by omega) hS5 u hw hu_gt
  have hdeg_b_pos : 1 ≤ (adjSet p Finset.univ b).card := hh.deg_pos (Finset.mem_univ b)
  by_cases hb2 : 2 ≤ (adjSet p Finset.univ b).card
  · left
    -- At least 2 distinct live edges touch {a, b}, and none of them lie in liveIn p S.
    have hex : ∃ c ∈ adjSet p Finset.univ b, c ≠ a := by
      have hc : ((adjSet p Finset.univ b).erase a).card ≥ 1 := by
        rw [Finset.card_erase_of_mem (mem_adjSet.mpr ⟨Finset.mem_univ a, hab.symm⟩)]
        omega
      obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hc
      exact ⟨c, (Finset.mem_erase.mp hc_mem).2, (Finset.mem_erase.mp hc_mem).1⟩
    obtain ⟨c, hc_mem, hca⟩ := hex
    obtain ⟨_, hbc⟩ := mem_adjSet.mp hc_mem
    obtain ⟨d1, hd1_live, ha1, hb1, hne_ab⟩ := hab
    obtain ⟨d2, hd2_live, hb2m, hc2, hne_bc⟩ := hbc
    have hd12 : d1 ≠ d2 := by
      intro heq; subst d2
      have hdeq := die_pair_eq ha1 hb1 hne_ab
      have hc_in : c ∈ ({a, b} : Finset (Fin 7)) := hdeq ▸ hc2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with rfl | rfl
      · exact hca rfl
      · exact hne_bc.symm rfl
    have hnot1 : d1 ∉ liveIn p S := fun h => by
      have hsub := (Finset.mem_filter.mp h).2 ha1
      exact (Finset.mem_sdiff.mp hsub).2 (by simp)
    have hnot2 : d2 ∉ liveIn p S := fun h => by
      have hsub := (Finset.mem_filter.mp h).2 hb2m
      exact (Finset.mem_sdiff.mp hsub).2 (by simp)
    have hsub : insert d1 (insert d2 (liveIn p S)) ⊆ live p :=
      Finset.insert_subset hd1_live (Finset.insert_subset hd2_live (Finset.filter_subset _ _))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hd12, hnot1]),
      Finset.card_insert_of_notMem hnot2] at hc
    omega
  · by_cases hS6 : 6 ≤ (liveIn p S).card
    · left
      obtain ⟨d1, hd1_live, ha1, _, _⟩ := hab
      have hnot1 : d1 ∉ liveIn p S := fun h => by
        have hsub := (Finset.mem_filter.mp h).2 ha1
        exact (Finset.mem_sdiff.mp hsub).2 (by simp)
      have hsub : insert d1 (liveIn p S) ⊆ live p :=
        Finset.insert_subset hd1_live (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot1] at hc
      omega
    · right
      exact ⟨S, hS5, five_eq_five_is_c5 p hS5 hSdeg (by omega), u, hu_gt⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.LeafPeel
