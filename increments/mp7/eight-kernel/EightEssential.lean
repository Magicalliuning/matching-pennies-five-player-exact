import EightEdgeWitData
import EightEdgeCerts
import EightPeel
import EightAction
import EightTables

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

lemma eval8_complement_sym (p : Fin 8 → ℝ) (g : Fin 7 → (Fin 8 → Bool) → Bool) (a : I) (k : ℕ) :
    let pF : Fin 8 → ℝ := fun j => 1 - p j
    let gF : Fin 7 → (Fin 8 → Bool) → Bool := fun i z => !(g i (fun j => !(z j)))
    let aF : I := ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2, sub_le_self _ a.property.1⟩
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) =
    min ((aF : ℝ) ^ k * eval8 pF (fun z => gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z && gF 5 z && gF 6 z))
        ((1 - (aF : ℝ)) ^ k * eval8 pF (fun z => (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z) && (!gF 5 z) && (!gF 6 z))) := by
  intro pF gF aF
  let flE : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
    { toFun := fun z j => !(z j), invFun := fun z j => !(z j),
      left_inv := fun z => funext fun j => Bool.not_not _,
      right_inv := fun z => funext fun j => Bool.not_not _ }
  have hfl_eval (bl : Bool) :
      eval8 pF (fun z => if bl then gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z && gF 5 z && gF 6 z
                         else (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z) && (!gF 5 z) && (!gF 6 z)) =
      eval8 p (fun z => if bl then (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)
                        else g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) := by
    unfold eval8; rw [← Equiv.sum_comp flE]; apply Finset.sum_congr rfl; intro z _
    have hmu : mu8 pF (flE z) = mu8 p z := by
      unfold mu8; apply Finset.prod_congr rfl; intro j _; simp only [pF, flE, Equiv.coe_fn_mk]; cases z j <;> simp
    rw [hmu]; congr 1; simp only [gF, flE, Equiv.coe_fn_mk, Bool.not_not]
  have hH : eval8 pF (fun z => gF 0 z && gF 1 z && gF 2 z && gF 3 z && gF 4 z && gF 5 z && gF 6 z) =
      eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z)) := by
    simpa using hfl_eval true
  have hT : eval8 pF (fun z => (!gF 0 z) && (!gF 1 z) && (!gF 2 z) && (!gF 3 z) && (!gF 4 z) && (!gF 5 z) && (!gF 6 z)) =
      eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z) := by
    simpa using hfl_eval false
  rw [hH, hT, min_comm]; dsimp only [aF]; rw [show (1 : ℝ) - (1 - (a : ℝ)) = (a : ℝ) by ring]

/-- Helper: given any `f : Fin 8 → Bool → Bool` depending only on 2/3/4 coordinates,
extracts its bitmask or peels an ignored edge! -/
lemma ess2_or_peel {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 k1 : Fin 7) (hik0 : i0 ≠ k0) (hik1 : i0 ≠ k1)
    (j0 j1 : Fin 8) (hj01 : j0 ≠ j1) (he0 : (e j0).val = {i0, k0}) (he1 : (e j1).val = {i0, k1})
    (hinc : ∀ j : Fin 8, i0 ∈ (e j).val → j = j0 ∨ j = j1)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    (∃ m ∈ SevenEdgeWitData.f2List, ∀ u, (lift2_8 j0.val j1.val m).testBit (bits8 u) = g i0 u) ∨
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  let f (x y : Bool) : Bool := g i0 (Function.update (Function.update (fun _ => false) j0 x) j1 y)
  have hf_eq (z : Fin 8 → Bool) : g i0 z = f (z j0) (z j1) :=
    hseen i0 _ _ fun j hj => by
      rcases hinc j hj with rfl | rfl
      · simp [Function.update_of_ne hj01]
      · simp
  by_cases h0 : ∃ y, f false y ≠ f true y
  · by_cases h1 : ∃ x, f x false ≠ f x true
    · left
      have hfm : ∀ x x' y y', (x = true → x' = true) → (y = true → y' = true) → f x y = true → f x' y' = true :=
        fun x x' y y' hx hy h => hg_mono i0 _ _ (fun j hj => by
          by_cases h1' : j = j1
          · subst h1'; simp at hj ⊢; exact hy hj
          · by_cases h0' : j = j0
            · subst h0'; simp [hj01] at hj ⊢; exact hx hj
            · simp [h1', h0'] at hj) h
      refine ⟨mask2Of f, mask2Of_mem_f2List hfm h0 h1, fun u => ?_⟩
      unfold lift2_8
      rw [testBit_foldl_or256, decide_eq_true (testBit_bits8_lt u), Bool.true_and,
          coord8 u j0, coord8 u j1, mask2Of_testBit, hf_eq u]
    · right; push Not at h1
      refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k1 hik1 j1 he1 (fun z => ?_) a hw
      rw [hf_eq, hf_eq, Function.update_of_ne hj01, Function.update_of_ne hj01, Function.update_self, Function.update_self]
      exact h1 (z j0)
  · right; push Not at h0
    refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k0 hik0 j0 he0 (fun z => ?_) a hw
    rw [hf_eq, hf_eq, Function.update_of_ne hj01.symm, Function.update_of_ne hj01.symm, Function.update_self, Function.update_self]
    exact h0 (z j1)

lemma ess3_or_peel {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 k1 k2 : Fin 7) (hik0 : i0 ≠ k0) (hik1 : i0 ≠ k1) (hik2 : i0 ≠ k2)
    (j0 j1 j2 : Fin 8) (hj01 : j0 ≠ j1) (hj02 : j0 ≠ j2) (hj12 : j1 ≠ j2)
    (he0 : (e j0).val = {i0, k0}) (he1 : (e j1).val = {i0, k1}) (he2 : (e j2).val = {i0, k2})
    (hinc : ∀ j : Fin 8, i0 ∈ (e j).val → j = j0 ∨ j = j1 ∨ j = j2)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    (∃ m ∈ SevenEdgeWitData.f3List, ∀ u, (lift3_8 j0.val j1.val j2.val m).testBit (bits8 u) = g i0 u) ∨
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  let f (x y z' : Bool) : Bool :=
    g i0 (Function.update (Function.update (Function.update (fun _ => false) j0 x) j1 y) j2 z')
  have hf_eq (z : Fin 8 → Bool) : g i0 z = f (z j0) (z j1) (z j2) :=
    hseen i0 _ _ fun j hj => by
      rcases hinc j hj with rfl | rfl | rfl
      · simp [Function.update_of_ne hj02, Function.update_of_ne hj01]
      · simp [Function.update_of_ne hj12]
      · simp
  by_cases h0 : ∃ y z', f false y z' ≠ f true y z'
  · by_cases h1 : ∃ x z', f x false z' ≠ f x true z'
    · by_cases h2 : ∃ x y, f x y false ≠ f x y true
      · left
        have hfm : ∀ x x' y y' z1 z2, (x = true → x' = true) → (y = true → y' = true) → (z1 = true → z2 = true) →
            f x y z1 = true → f x' y' z2 = true := fun x x' y y' z1 z2 hx hy hz h =>
          hg_mono i0 _ _ (fun j hj => by
            by_cases h2' : j = j2
            · subst h2'; simp at hj ⊢; exact hz hj
            · by_cases h1' : j = j1
              · subst h1'; simp [hj12] at hj ⊢; exact hy hj
              · by_cases h0' : j = j0
                · subst h0'; simp [hj02, hj01] at hj ⊢; exact hx hj
                · simp [h2', h1', h0'] at hj) h
        refine ⟨mask3Of f, mask3Of_mem_f3List hfm h0 h1 h2, fun u => ?_⟩
        unfold lift3_8
        rw [testBit_foldl_or256, decide_eq_true (testBit_bits8_lt u), Bool.true_and,
            coord8 u j0, coord8 u j1, coord8 u j2, mask3Of_testBit, hf_eq u]
      · right; push Not at h2
        refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k2 hik2 j2 he2 (fun z => ?_) a hw
        rw [hf_eq, hf_eq, Function.update_of_ne hj02, Function.update_of_ne hj02,
            Function.update_of_ne hj12, Function.update_of_ne hj12, Function.update_self, Function.update_self]
        exact h2 (z j0) (z j1)
    · right; push Not at h1
      refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k1 hik1 j1 he1 (fun z => ?_) a hw
      rw [hf_eq, hf_eq, Function.update_of_ne hj01, Function.update_of_ne hj01,
          Function.update_of_ne hj12.symm, Function.update_of_ne hj12.symm, Function.update_self, Function.update_self]
      exact h1 (z j0) (z j2)
  · right; push Not at h0
    refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k0 hik0 j0 he0 (fun z => ?_) a hw
    rw [hf_eq, hf_eq, Function.update_of_ne hj01.symm, Function.update_of_ne hj01.symm,
        Function.update_of_ne hj02.symm, Function.update_of_ne hj02.symm, Function.update_self, Function.update_self]
    exact h0 (z j1) (z j2)

lemma ess4_or_peel {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n) (h7k : n = 7 + 2 * k)
    (p : Fin 8 → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (e : Fin 8 → Die 7) (he_inj : Function.Injective e)
    (g : Fin 7 → (Fin 8 → Bool) → Bool)
    (hg_mono : ∀ i z z', (∀ j, z j = true → z' j = true) → g i z = true → g i z' = true)
    (hseen : ∀ i z z', (∀ j, i ∈ (e j).val → z j = z' j) → g i z = g i z')
    (i0 k0 k1 k2 k3 : Fin 7) (hik0 : i0 ≠ k0) (hik1 : i0 ≠ k1) (hik2 : i0 ≠ k2) (hik3 : i0 ≠ k3)
    (j0 j1 j2 j3 : Fin 8) (hj01 : j0 ≠ j1) (hj02 : j0 ≠ j2) (hj03 : j0 ≠ j3)
    (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3)
    (he0 : (e j0).val = {i0, k0}) (he1 : (e j1).val = {i0, k1}) (he2 : (e j2).val = {i0, k2}) (he3 : (e j3).val = {i0, k3})
    (hinc : ∀ j : Fin 8, i0 ∈ (e j).val → j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    (∃ m ∈ SevenEdgeWitData.f4List, ∀ u, (lift4_8 j0.val j1.val j2.val j3.val m).testBit (bits8 u) = g i0 u) ∨
    min ((a : ℝ) ^ k * eval8 p (fun z => g 0 z && g 1 z && g 2 z && g 3 z && g 4 z && g 5 z && g 6 z))
        ((1 - (a : ℝ)) ^ k * eval8 p (fun z => (!g 0 z) && (!g 1 z) && (!g 2 z) && (!g 3 z) && (!g 4 z) && (!g 5 z) && (!g 6 z))) ≤ w := by
  let f (a1 b1 c1 d1 : Bool) : Bool :=
    g i0 (Function.update (Function.update (Function.update (Function.update (fun _ => false) j0 a1) j1 b1) j2 c1) j3 d1)
  have hf_eq (z : Fin 8 → Bool) : g i0 z = f (z j0) (z j1) (z j2) (z j3) :=
    hseen i0 _ _ fun j hj => by
      rcases hinc j hj with rfl | rfl | rfl | rfl
      · simp [Function.update_of_ne hj03, Function.update_of_ne hj02, Function.update_of_ne hj01]
      · simp [Function.update_of_ne hj13, Function.update_of_ne hj12]
      · simp [Function.update_of_ne hj23]
      · simp
  by_cases h0 : ∃ b c d, f false b c d ≠ f true b c d
  · by_cases h1 : ∃ a' c d, f a' false c d ≠ f a' true c d
    · by_cases h2 : ∃ a' b d, f a' b false d ≠ f a' b true d
      · by_cases h3 : ∃ a' b c, f a' b c false ≠ f a' b c true
        · left
          have hfm : ∀ a1 a2 b1 b2 c1 c2 d1 d2, (a1 = true → a2 = true) → (b1 = true → b2 = true) →
              (c1 = true → c2 = true) → (d1 = true → d2 = true) → f a1 b1 c1 d1 = true → f a2 b2 c2 d2 = true :=
            fun a1 a2 b1 b2 c1 c2 d1 d2 ha hb hc hd h =>
            hg_mono i0 _ _ (fun j hj => by
              by_cases h3' : j = j3
              · subst h3'; simp at hj ⊢; exact hd hj
              · by_cases h2' : j = j2
                · subst h2'; simp [hj23] at hj ⊢; exact hc hj
                · by_cases h1' : j = j1
                  · subst h1'; simp [hj13, hj12] at hj ⊢; exact hb hj
                  · by_cases h0' : j = j0
                    · subst h0'; simp [hj03, hj02, hj01] at hj ⊢; exact ha hj
                    · simp [h3', h2', h1', h0'] at hj) h
          refine ⟨mask4Of f, mask4Of_mem_f4List hfm h0 h1 h2 h3, fun u => ?_⟩
          unfold lift4_8
          rw [testBit_foldl_or256, decide_eq_true (testBit_bits8_lt u), Bool.true_and,
              coord8 u j0, coord8 u j1, coord8 u j2, coord8 u j3, mask4Of_testBit, hf_eq u]
        · right; push Not at h3
          refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k3 hik3 j3 he3 (fun z => ?_) a hw
          rw [hf_eq, hf_eq, Function.update_of_ne hj03, Function.update_of_ne hj03,
              Function.update_of_ne hj13, Function.update_of_ne hj13,
              Function.update_of_ne hj23, Function.update_of_ne hj23, Function.update_self, Function.update_self]
          exact h3 (z j0) (z j1) (z j2)
      · right; push Not at h2
        refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k2 hik2 j2 he2 (fun z => ?_) a hw
        rw [hf_eq, hf_eq, Function.update_of_ne hj02, Function.update_of_ne hj02,
            Function.update_of_ne hj12, Function.update_of_ne hj12,
            Function.update_of_ne hj23.symm, Function.update_of_ne hj23.symm, Function.update_self, Function.update_self]
        exact h2 (z j0) (z j1) (z j3)
    · right; push Not at h1
      refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k1 hik1 j1 he1 (fun z => ?_) a hw
      rw [hf_eq, hf_eq, Function.update_of_ne hj01, Function.update_of_ne hj01,
          Function.update_of_ne hj12.symm, Function.update_of_ne hj12.symm,
          Function.update_of_ne hj13.symm, Function.update_of_ne hj13.symm, Function.update_self, Function.update_self]
      exact h1 (z j0) (z j2) (z j3)
  · right; push Not at h0
    refine peel_eval8_edge ho hn h7k p hp e he_inj g hseen i0 k0 hik0 j0 he0 (fun z => ?_) a hw
    rw [hf_eq, hf_eq, Function.update_of_ne hj01.symm, Function.update_of_ne hj01.symm,
        Function.update_of_ne hj02.symm, Function.update_of_ne hj02.symm,
        Function.update_of_ne hj03.symm, Function.update_of_ne hj03.symm, Function.update_self, Function.update_self]
    exact h0 (z j1) (z j2) (z j3)

/-- Helper: complement of a `lift2_8 e0 e1 14` (`OR`) is `lift2_8 e0 e1 8` (`AND`)! -/
lemma lift2_or_complement (e0 e1 : Fin 8) (g : (Fin 8 → Bool) → Bool)
    (hg : ∀ u, (lift2_8 e0.val e1.val 14).testBit (bits8 u) = g u) (u : Fin 8 → Bool) :
    (lift2_8 e0.val e1.val 8).testBit (bits8 u) = !(g (fun j => !(u j))) := by
  have h1 := hg (fun j => !(u j))
  unfold lift2_8 at h1 ⊢
  rw [testBit_foldl_or256, decide_eq_true (testBit_bits8_lt _), Bool.true_and,
      coord8 _ e0, coord8 _ e1] at h1 ⊢
  rw [← h1]
  cases u e0 <;> cases u e1 <;> decide

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
