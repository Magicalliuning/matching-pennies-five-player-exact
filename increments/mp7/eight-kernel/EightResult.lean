import OddKernel
import EightEdgeWitData
import EightEdgeCerts
import EightGraph1
import EightGraph2
import EightGraph3
import EightGraph4
import EightGraph5

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

/-- **Main Round-4 All-Odd 7-Player Theorem (ALL odd `n = 7 + 2k ≥ 7`)**:
every 7-player subset `S` strictly beating `max groupPairsValues ((n - 3) / 2)` is Hall-free
and has **at least 9 live internal edges**! -/
theorem seven_liveIn_ge_nine {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 7) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ 9 ≤ (liveIn p S).card := by
  classical
  have h7k : n = 7 + 2 * k := by omega
  obtain ⟨hhh, hge8⟩ := seven_liveIn_ge_eight ho hn p t hs hS a hw hgt
  refine ⟨hhh, ?_⟩
  by_contra! hlt9
  have hcard8 : (liveIn p S).card = 8 := by omega
  -- Every vertex in `S` has degree ≥ 2 (else `leaf_peel` drops `{x, y}` and removes `{x, y}`, leaving
  -- `B` of size 5 with `|liveIn p B| ≤ 7 < 8`, contradicting `SevenEdge5.five_liveIn_ge_eight`!).
  have hmin2 : ∀ x ∈ S, 2 ≤ (adjSet p S x).card := by
    by_contra! hlt2
    obtain ⟨x, hxS, hx_lt⟩ := hlt2
    have hx_pos := hhh.deg_pos hxS
    have hx1 : (adjSet p S x).card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx1
    have hy_mem : y ∈ adjSet p S x := by rw [hy_eq]; simp
    obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
    obtain ⟨u, hu⟩ := leaf_peel (k := k) p t hxS hyS hxy.ne hy_eq a
    let B := S \ {x, y}
    obtain ⟨hc,hl⟩ := OddKernel.prune_card hxS hyS hxy
    change B.card+2=S.card at hc
    change (liveIn p B).card+1 ≤ (liveIn p S).card at hl
    have hB5 : B.card=5 := by omega
    have h8 := (five_liveIn_ge_eight ho (by omega) p t (by omega) hB5 u hw (hgt.trans_le hu)).2.2
    omega
  -- `S` is connected (any proper split `S = A ∪ B` has an even component `A` of size 2 by `seven_even_comp_is_two`,
  -- whose vertex has deg ≥ 2 in `A`, impossible since `|A| = 2` has max degree 1!).
  have hconnS : ∀ T : Finset (Fin n), T ⊆ S → T.Nonempty → T ≠ S → ∃ x ∈ T, ∃ y ∈ S \ T, Adj p x y := by
    intro T hTS hTne hTneq
    by_contra! hsep
    let A := T; let B := S \ T
    have hdisj : Disjoint A B := Finset.disjoint_sdiff
    have hAB : A ∪ B = S := Finset.union_sdiff_of_subset hTS
    have hBne : B.Nonempty := Finset.sdiff_nonempty.mpr fun h => hTneq (Finset.Subset.antisymm hTS h)
    have hsum7 : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, hAB, hS]
    -- One of `A, B` has even positive cardinality `2r`!
    have hdeg_in (X Y : Finset (Fin n)) (hXY : X ∪ Y = S) (hXsep : ∀ x ∈ X, ∀ y ∈ Y, ¬ Adj p x y)
        (hXcard : X.card = 2) : False := by
      obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hsub : adjSet p S x ⊆ X.erase x := fun y hy => by
        obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy
        have hyX : y ∈ X := by
          rw [← hXY] at hyS; rcases Finset.mem_union.mp hyS with h | h
          · exact h
          · exact (hXsep x hxX y h hxy).elim
        exact Finset.mem_erase.mpr ⟨hxy.ne.symm, hyX⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxX, hXcard] at hc
      have := hmin2 x (hXY ▸ Finset.mem_union_left Y hxX); omega
    rcases Nat.even_or_odd A.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hrpos : 0 < r := by have hp : 0<A.card := hTne.card_pos; omega
      have hres := seven_even_comp_is_two ho hn p t hdisj hsep hrpos (by omega)
        (by rw [hAB, hS]) (by rw [hAB]; exact hs) a hw (by rw [hAB]; exact hgt)
      exact hdeg_in A B hAB hsep hres.2.1
    · have hBeven : ∃ r', B.card = 2 * r' ∧ 0 < r' := ⟨3 - r, by omega, by have := hBne.card_pos; omega⟩
      obtain ⟨r', hr'eq, hr'pos⟩ := hBeven
      have hres := seven_even_comp_is_two ho hn p t hdisj.symm (fun y hy x hx h => hsep x hx y hy h.symm)
        hr'pos hr'eq (by rw [Finset.union_comm, hAB, hS]) (by rw [Finset.union_comm, hAB]; exact hs) a hw
        (by rw [Finset.union_comm, hAB]; exact hgt)
      exact hdeg_in B A (by rw [Finset.union_comm, hAB]) (fun y hy x hx h => hsep x hx y hy h.symm) hres.2.1
  -- Transfer `S` to `Fin 7` and classify via `seven_eq_eight_classify` → `G1..G5`!
  let eS := Finset.equivFinOfCardEq hS
  let v : Fin 7 → Fin n := fun i => (eS.symm i).1
  have hv_inj : Function.Injective v := fun i j h => eS.symm.injective (Subtype.ext h)
  have hSeq : S = Finset.univ.image v := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, v]
    constructor
    · intro hx; exact ⟨eS ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (eS.symm i).2
  let q7 : Seven.Bias := fun d => p ⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d.property⟩
  have hadj_q7 (i j : Fin 7) : Adj q7 i j ↔ Adj p (v i) (v j) := by
    constructor
    · rintro ⟨d, hd, hi, hj, hne⟩
      refine ⟨⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d.property⟩, ?_,
        Finset.mem_image_of_mem v hi, Finset.mem_image_of_mem v hj, fun h => hne (hv_inj h)⟩
      simpa [q7, mem_live] using hd
    · rintro ⟨d, hd, hi, hj, hne⟩
      have hdeq : d.val = {v i, v j} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
        (by rw [Finset.card_pair hne, d.property])).symm
      let d7 : Die 7 := ⟨{i, j}, Finset.card_pair fun h => hne (congrArg v h)⟩
      refine ⟨d7, ?_, by simp [d7], by simp [d7], fun h => hne (congrArg v h)⟩
      rw [mem_live]; dsimp only [q7]
      have hsub : (⟨d7.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d7.property⟩ : Die n) = d :=
        Subtype.ext (by rw [hdeq]; simp [d7])
      rw [hsub]; exact mem_live.mp hd
  have hlive_q7 : (live q7).card = 8 := by
    let liftD : Die 7 ↪ Die n := ⟨fun d => ⟨d.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d.property⟩,
      fun d1 d2 h => Subtype.ext (Finset.image_injective hv_inj (congrArg Subtype.val h))⟩
    have himg : (live q7).map liftD = liveIn p S := by
      ext d; simp only [Finset.mem_map, liveIn, Finset.mem_filter, mem_live, liftD]
      constructor
      · rintro ⟨d7, hd7, rfl⟩
        refine ⟨hd7, fun x hx => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hSeq]; exact Finset.mem_image_of_mem v (Finset.mem_univ i)
      · rintro ⟨hdl, hds⟩
        obtain ⟨x, y, hxy, hdeq⟩ := Finset.card_eq_two.mp d.property
        have hxS : x ∈ S := hds (by rw [hdeq]; simp); have hyS : y ∈ S := hds (by rw [hdeq]; simp)
        rw [hSeq] at hxS hyS
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
        let d7 : Die 7 := ⟨{i, j}, Finset.card_pair fun h => hxy (congrArg v h)⟩
        have hEq : (⟨d7.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d7.property⟩ : Die n) = d :=
          Subtype.ext (by rw [hdeq]; simp [d7])
        exact ⟨d7, by simpa [q7, hEq] using hdl, hEq⟩
    rw [← Finset.card_map liftD, himg, hcard8]
  have hdeg2_q7 (i : Fin 7) : 2 ≤ (adjSet q7 Finset.univ i).card := by
    have himg : (adjSet q7 Finset.univ i).image v = adjSet p S (v i) := by
      ext x; simp only [Finset.mem_image, mem_adjSet, Finset.mem_univ, true_and, hadj_q7]
      constructor
      · rintro ⟨j, hij, rfl⟩; exact ⟨by rw [hSeq]; exact Finset.mem_image_of_mem v (Finset.mem_univ j), hij⟩
      · rintro ⟨hxS, hix⟩; rw [hSeq] at hxS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS; exact ⟨j, hix, rfl⟩
    rw [← Finset.card_image_of_injective _ hv_inj, himg]
    exact hmin2 (v i) (by rw [hSeq]; exact Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hconn_q7 : ∀ T : Finset (Fin 7), T.Nonempty → T ≠ Finset.univ → ∃ x ∈ T, ∃ y ∉ T, Adj q7 x y := by
    intro T hTne hTneq
    have hTS : T.image v ⊆ S := by rw [hSeq]; exact Finset.image_subset_image (Finset.subset_univ T)
    have hTneqS : T.image v ≠ S := fun h => hTneq (Finset.image_injective hv_inj (h.trans hSeq))
    obtain ⟨x, hx, y, hy, hxy⟩ := hconnS (T.image v) hTS (hTne.image v) hTneqS
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy
    rw [hSeq] at hyS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
    exact ⟨i, hiT, j, fun hjT => hyT (Finset.mem_image_of_mem v hjT), (hadj_q7 i j).mpr hxy⟩
  have hsh_q7 : ∀ Iset C : Finset (Fin 7), 2 ≤ Iset.card →
      (∀ x ∈ Iset, ∀ y ∈ Iset, ¬ Adj q7 x y) →
      (∀ x ∈ Iset, ∀ y : Fin 7, Adj q7 x y → y ∈ C) → Iset.card + 1 ≤ C.card := by
    intro Iset C hI2 hII hN
    have hres := seven_strict_hall_ge_two (Iset:=Iset.image v) (C:=C.image v) ho hn p t hs hS
      (by rw [hSeq]; exact Finset.image_subset_image (Finset.subset_univ Iset))
      (by rw [hSeq]; exact Finset.image_subset_image (Finset.subset_univ C))
      (by rw [Finset.card_image_of_injective _ hv_inj]; exact hI2)
      (fun x hx y hy hxy => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact hII i hi j hj ((hadj_q7 i j).mpr hxy))
      (fun x hx y hyS hxy => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [hSeq] at hyS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyS
        exact Finset.mem_image_of_mem v (hN i hi j ((hadj_q7 i j).mpr hxy)))
      a hw hgt
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_image_of_injective _ hv_inj] at hres
    exact hres
  have hlift_iso (target : Fin 7 → Fin 7 → Prop) (h : IsGraph7 q7 Finset.univ target) : IsGraph7 p S target := by
    obtain ⟨u, hu_inj, hu_eq, hu_adj⟩ := h
    refine ⟨v ∘ u, hv_inj.comp hu_inj, ?_, fun i j => by simpa [Function.comp_apply, hadj_q7] using hu_adj i j⟩
    rw [hSeq, Finset.image_comp, ← hu_eq]
  rcases seven_eq_eight_classify q7 hlive_q7 hdeg2_q7 hconn_q7 hsh_q7 with h1 | h2 | h3 | h4 | h5
  · exact not_lt.mpr (g1_floorPay_le ho hn h7k p t (hlift_iso adjG1 h1) a hw) hgt
  · exact not_lt.mpr (g2_floorPay_le ho hn h7k p t (hlift_iso adjG2 h2) a hw) hgt
  · exact not_lt.mpr (g3_floorPay_le ho hn h7k p t (hlift_iso adjG3 h3) a hw) hgt
  · exact not_lt.mpr (g4_floorPay_le ho hn h7k p t (hlift_iso adjG4 h4) a hw) hgt
  · exact not_lt.mpr (g5_floorPay_le ho hn h7k p t (hlift_iso adjG5 h5) a hw) hgt

/-- **Seven-player global 9-edge counterexample barrier**:
every strict counterexample to `value 7 = max groupPairsValues 2` is Hall-free
and has **at least 9 live edges**! -/
theorem seven_counter_edges_ge_nine {p : Seven.Bias} {t : Seven.Tab} {w : ℝ}
    (ht : Seven.Least p t (value 7) w)
    (hnot : ¬ IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 9 ≤ (live p).card := by
  obtain ⟨wc, hwc, _, _⟩ := Seven.threshold_interval
  have hgt : wc < value 7 := (Seven.seven_lower hwc.1).lt_of_ne fun heq => hnot (heq ▸ hwc)
  have hfp : wc < floorPay p t Finset.univ 0 0 := by
    have hmin : wc < min (headPoly p t) (tailPoly p t) := by
      rw [ht.balancedH, ht.balancedT, min_self]; exact hgt
    simpa [floorPay, col, unanimous, headPoly, tailPoly, avg, face] using hmin
  obtain ⟨hh, h9⟩ := seven_liveIn_ge_nine (k := 0) (by decide) (by decide) p t (by simp) (by simp) 0 hwc hfp
  have hlive : liveIn p Finset.univ = live p := by ext d; simp [liveIn]
  rw [hlive] at h9
  exact ⟨hh, h9⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
