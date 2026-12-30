import EightEmbedding
import ChainCompress

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open EightEdge7 (avg_eq_sum_over_edges)
noncomputable section

lemma embed_to_n {n m : ℕ} (hm : m ≤ n)
    (q₀ : Die m → I) (t₀ : Table m) :
    ∃ (q : Die n → I) (t : Table n) (S : Finset (Fin n)),
      S.card = m ∧
      (liveIn q S).card = (live q₀).card ∧
      (∀ bl : Bool, col q t S bl = avg q₀ (fun z => ∏ i : Fin m, face bl (t₀ i fun d => z d.val))) := by
  classical
  let emb : Fin m ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S : Finset (Fin n) := Finset.univ.map emb
  have hS₀ : S.card = m := by simp [S]
  let liftD (d : Die m) : Die n := ⟨d.val.map emb, by rw [Finset.card_map]; exact d.property⟩
  have hlift_inj : Function.Injective liftD := fun d1 d2 h => Subtype.ext (by
    have := congrArg Subtype.val h; exact Finset.map_injective emb this)
  let q : Die n → I := fun d => if h : ∃ d₀ : Die m, liftD d₀ = d then q₀ h.choose else 0
  have hq_lift (d₀ : Die m) : q (liftD d₀) = q₀ d₀ := by
    dsimp only [q]; rw [dif_pos ⟨d₀, rfl⟩]; congr 1
    exact hlift_inj (Exists.choose_spec (⟨d₀, rfl⟩ : ∃ x, liftD x = liftD d₀))
  have hq_out (d : Die n) (hd : ¬ ∃ d₀ : Die m, liftD d₀ = d) : q d = 0 := by
    dsimp only [q]; rw [dif_neg hd]
  have hlive_eq : liveIn q S = (live q₀).map ⟨liftD, hlift_inj⟩ := by
    ext d; simp only [liveIn, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, mem_live]
    constructor
    · rintro ⟨⟨h0, h1⟩, hsub⟩
      by_cases hex : ∃ d₀ : Die m, liftD d₀ = d
      · obtain ⟨d₀, rfl⟩ := hex
        rw [hq_lift] at h0 h1
        exact ⟨d₀, ⟨h0, h1⟩, rfl⟩
      · rw [hq_out d hex] at h0; norm_num at h0
    · rintro ⟨d₀, ⟨h0, h1⟩, rfl⟩
      rw [hq_lift]
      refine ⟨⟨h0, h1⟩, fun x hx => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hlive_card : (liveIn q S).card = (live q₀).card := by rw [hlive_eq, Finset.card_map]
  let t : Table n := fun x s =>
    if hx : x.val < m then
      let i : Fin m := ⟨x.val, hx⟩
      t₀ i (fun d₀ => s ⟨liftD d₀.val, by
        simp only [liftD, Finset.mem_map]; exact ⟨i, d₀.property, rfl⟩⟩)
    else 0
  refine ⟨q, t, S, hS₀, hlive_card, fun bl => ?_⟩
  let E₀ : Finset (Die m) := Finset.univ
  let embD : Die m ↪ Die n := ⟨liftD, hlift_inj⟩
  let En : Finset (Die n) := E₀.map embD
  have hmemD (d₀ : Die m) : liftD d₀ ∈ En := Finset.mem_map.mpr ⟨d₀, Finset.mem_univ d₀, rfl⟩
  rw [col, avg_eq_sum_over_edges En q]
  let eE : (Outcome m) ≃ (En → Bool) :=
    { toFun := fun z d => z (Finset.mem_map.mp d.2).choose
      invFun := fun b d₀ => b ⟨liftD d₀, hmemD d₀⟩
      left_inv := fun z => funext fun d₀ => by
        dsimp only; congr 1
        exact hlift_inj (Finset.mem_map.mp (hmemD d₀)).choose_spec.2
      right_inv := fun b => funext fun ⟨d, hd⟩ => by
        dsimp only; congr 1; exact Subtype.ext (Finset.mem_map.mp hd).choose_spec.2 }
  rw [← Equiv.sum_comp eE]
  change ∑ b : Outcome m, _ = ∑ z : Outcome m, mass q₀ z * ∏ i : Fin m, face bl (t₀ i fun d => z d.val)
  apply Finset.sum_congr rfl; intro b _
  have hmu : (∏ d : En, prob (q d.1) (eE b d)) = mass q₀ b := by
    let eIdx : Die m ≃ En :=
      { toFun := fun d₀ => ⟨liftD d₀, hmemD d₀⟩
        invFun := fun d => (Finset.mem_map.mp d.2).choose
        left_inv := fun d₀ => hlift_inj (Finset.mem_map.mp (hmemD d₀)).choose_spec.2
        right_inv := fun d => Subtype.ext (Finset.mem_map.mp d.2).choose_spec.2 }
    rw [← Equiv.prod_comp eIdx]; unfold mass
    apply Finset.prod_congr rfl; intro d₀ _
    have hv : eE b (eIdx d₀) = b d₀ := congrFun (eE.left_inv b) d₀
    change prob (q (liftD d₀)) (eE b (eIdx d₀)) = prob (q₀ d₀) (b d₀)
    rw [hq_lift, hv]
  let qB : Die n → I := fun d => if h : d ∈ En then (if eE b ⟨d, h⟩ then 1 else 0) else q d
  have havg_b : avg qB (fun z => unanimous t S bl z) = ∏ i : Fin m, face bl (t₀ i fun d => b d.val) := by
    have hsupp : ∀ z : Outcome n, 0 < mass qB z → ∀ d₀ : Die m, z (liftD d₀) = b d₀ := by
      intro z hz d₀
      have hmem : liftD d₀ ∈ En := hmemD d₀
      have hs := support.mp hz (liftD d₀)
      dsimp only [qB] at hs; rw [dif_pos hmem] at hs
      have hv : eE b ⟨liftD d₀, hmem⟩ = b d₀ := congrFun (eE.left_inv b) d₀
      rw [hv] at hs
      cases h1 : b d₀ <;> cases h2 : z (liftD d₀) <;> simp [h1, h2, prob] at hs ⊢
    change ∑ z : Outcome n, mass qB z * unanimous t S bl z = _
    have hsum : ∑ z : Outcome n, mass qB z * unanimous t S bl z =
        ∑ z : Outcome n, mass qB z * (∏ i : Fin m, face bl (t₀ i fun d => b d.val)) := by
      apply Finset.sum_congr rfl; intro z _
      rcases (mass_good qB z).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        unfold unanimous; dsimp only [S]; rw [Finset.prod_map]
        apply Finset.prod_congr rfl; intro i _
        apply congrArg (face bl)
        dsimp only [t, emb, Function.Embedding.coeFn_mk]; rw [dif_pos (show (emb i).val < m from i.isLt)]
        apply congrArg (t₀ i); funext d₀; exact hsupp z hpos d₀.val
    rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome n, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
  rw [hmu, havg_b]

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
