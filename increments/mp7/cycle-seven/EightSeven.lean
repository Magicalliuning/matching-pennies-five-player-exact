import EightCycle

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3


noncomputable section

/-! ## 2. All-Odd 7-Player `≥ 8` Edges Theorem (`seven_liveIn_ge_eight`) -/

/-- **All-odd 7-player 8-edge barrier** (for EVERY odd `n = 7 + 2k ≥ 7`):
every 7-player subset `S` beating `w_{(n-3)/2}` is Hall-free
and has **at least 8 live internal edges**. -/
theorem seven_liveIn_ge_eight {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 7) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    HallFree p S ∧ 8 ≤ (liveIn p S).card := by
  classical
  have h7k : n = 7 + 2 * k := by omega
  have hhh : HallFree p S :=
    (odd_liveIn_ge_of_gt ho (by omega) p t hs (m' := 2) (by omega) rfl hw a hgt).1
  -- First prove: if `|liveIn p S| ≤ 7`, no leaf can exist (by `leaf_peel` + `five_liveIn_ge_eight`)!
  have hge8 : 8 ≤ (liveIn p S).card := by
    by_contra! hle7
    have hmin2 : ∀ i ∈ S, 2 ≤ (adjSet p S i).card := by
      by_contra! hlt2
      obtain ⟨x, hxS, hx_lt⟩ := hlt2
      have hx_pos := hhh.deg_pos hxS
      have hx1 : (adjSet p S x).card = 1 := by omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx1
      have hy_mem : y ∈ adjSet p S x := by rw [hy_eq]; simp
      obtain ⟨hyS, hxy⟩ := mem_adjSet.mp hy_mem
      obtain ⟨u, hu⟩ := leaf_peel (k := k) p t hxS hyS hxy.ne hy_eq a
      let B := S \ {x, y}
      have hB5 : B.card = 5 := by
        have hsub : ({x, y} : Finset (Fin n)) ⊆ S := Finset.insert_subset hxS (Finset.singleton_subset_iff.mpr hyS)
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        change B.card + ({x, y} : Finset (Fin n)).card = S.card at hc
        rw [Finset.card_pair hxy.ne, hS] at hc; omega
      have hlive_B : (liveIn p B).card ≤ 7 := by
        have hsubE : liveIn p B ⊆ liveIn p S := fun d hd => by
          simp only [liveIn, Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, hd.2.trans Finset.sdiff_subset⟩
        exact (Finset.card_le_card hsubE).trans (by omega)
      have h8 := (five_liveIn_ge_eight ho (by omega) p t (by omega) hB5 u hw (hgt.trans_le hu)).2.2
      omega
    have hsum := sum_deg_eq_two_edges p S
    have h14 : 14 ≤ ∑ i ∈ S, (adjSet p S i).card := by
      calc 14 = ∑ _i ∈ S, 2 := by rw [Finset.sum_const, hS]; norm_num
        _ ≤ ∑ i ∈ S, (adjSet p S i).card := Finset.sum_le_sum fun i hi => hmin2 i hi
    have hdeg2 : ∀ i ∈ S, (adjSet p S i).card = 2 := by
      intro i hi
      by_contra hne
      have h3 : 3 ≤ (adjSet p S i).card := by have := hmin2 i hi; omega
      have hsum_gt : 15 ≤ ∑ j ∈ S, (adjSet p S j).card := by
        rw [← Finset.add_sum_erase S _ hi]
        have hrest : 12 ≤ ∑ j ∈ S.erase i, (adjSet p S j).card := by
          calc 12 = ∑ _j ∈ S.erase i, 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hi, hS]; norm_num
            _ ≤ ∑ j ∈ S.erase i, (adjSet p S j).card :=
              Finset.sum_le_sum fun j hj => hmin2 j (Finset.mem_of_mem_erase hj)
        omega
      omega
    -- Transfer the 2-regular graph on `S` to `Fin 7` and apply `SixEdge.seven_eq_seven_classify`!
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
        have hd7_img : d7.val.image v = d.val := by rw [hdeq]; simp [d7]
        refine ⟨d7, ?_, by simp [d7], by simp [d7], fun h => hne (congrArg v h)⟩
        rw [mem_live]; dsimp only [q7]
        have hsub : (⟨d7.val.image v, by rw [Finset.card_image_of_injective _ hv_inj]; exact d7.property⟩ : Die n) = d :=
          Subtype.ext hd7_img
        rw [hsub]; exact mem_live.mp hd
    have hdeg2_q7 : ∀ i : Fin 7, (adjSet q7 Finset.univ i).card = 2 := fun i => by
      have hcard : (adjSet p S (v i)).card = (adjSet q7 Finset.univ i).card := by
        have himg : (adjSet q7 Finset.univ i).image v = adjSet p S (v i) := by
          ext x; simp only [Finset.mem_image, mem_adjSet, Finset.mem_univ, true_and, hadj_q7]
          constructor
          · rintro ⟨j, hij, rfl⟩; exact ⟨by rw [hSeq]; exact Finset.mem_image_of_mem v (Finset.mem_univ j), hij⟩
          · rintro ⟨hxS, hix⟩; rw [hSeq] at hxS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
            exact ⟨j, hix, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hv_inj]
      rw [← hcard]; exact hdeg2 (v i) (by rw [hSeq]; exact Finset.mem_image_of_mem v (Finset.mem_univ i))
    rcases seven_eq_seven_classify q7 hdeg2_q7 with ⟨u, hu_inj, hu_adj⟩ | ⟨u, hu_inj, hu_adj⟩
    · have hle := c7_all_odd_le ho hn h7k p t hS (v ∘ u) (hv_inj.comp hu_inj) (by
        rw [hSeq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          have hbij := Finite.injective_iff_bijective.mp hu_inj
          obtain ⟨j, rfl⟩ := hbij.2 i; exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨u j, rfl⟩)
        (fun i j => by simpa [Function.comp_apply, hadj_q7] using hu_adj i j) a hw
      exact not_lt.mpr hle hgt
    · -- `C₃ + C₄` component split: `A = {v (u 3), v (u 4), v (u 5), v (u 6)}` has card `4 = 2 * 2`,
      -- contradicting `seven_even_comp_is_two` (`r = 1`)!
      let vu := v ∘ u
      have hvu_inj : Function.Injective vu := hv_inj.comp hu_inj
      let A : Finset (Fin n) := ({3, 4, 5, 6} : Finset (Fin 7)).image vu
      let B : Finset (Fin n) := ({0, 1, 2} : Finset (Fin 7)).image vu
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hxB
        have := hvu_inj hEq; subst this
        simp at hi hj; omega
      have hAB : A ∪ B = S := by
        rw [hSeq]; ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, A, B, vu, Function.comp_apply]
        constructor
        · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨u i, rfl⟩
        · rintro ⟨i, rfl⟩
          obtain ⟨j, rfl⟩ := (Finite.injective_iff_bijective.mp hu_inj).2 i
          fin_cases j <;> simp
      have hsep : ∀ x ∈ A, ∀ y ∈ B, ¬ Adj p x y := by
        intro x hxA y hxB hxy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxB
        have := (hadj_q7 (u i) (u j)).mpr hxy
        rw [hu_adj] at this
        revert this hi hj; fin_cases i <;> fin_cases j <;> decide
      have hA4 : A.card = 2 * 2 := by rw [Finset.card_image_of_injective _ hvu_inj]; decide
      have hres := seven_even_comp_is_two ho hn p t hdisj hsep (r := 2) (by decide) hA4
        (by rw [hAB, hS]) (by rw [hAB]; exact hs) a hw (by rw [hAB]; exact hgt)
      omega
  exact ⟨hhh, hge8⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
