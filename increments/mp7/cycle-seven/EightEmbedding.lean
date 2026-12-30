import EightEdgeK3
import SevenEdge5

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3


noncomputable section

lemma avg_eq_sum_over_edges {n : ℕ} (E : Finset (Die n)) :
    ∀ (p : Die n → I) (f : Outcome n → ℝ),
      avg p f = ∑ b : E → Bool, (∏ d : E, prob (p d.1) (b d)) *
        avg (fun d => if h : d ∈ E then (if b ⟨d, h⟩ then 1 else 0) else p d) f := by
  classical
  have hpin : ∀ (p : Die n → I) (d : Die n) (b : Bool) (x : Die n),
      pin p d b x = if x = d then (if b then 1 else 0) else p x := fun p d b x => by
    by_cases h : x = d
    · subst x; cases b <;> simp [pin]
    · rw [if_neg h]; exact Function.update_of_ne h _ _
  induction E using Finset.induction_on with
  | empty =>
    intro p f
    simp only [Finset.notMem_empty, ↓reduceDIte]
    have huniq : ∀ b : (∅ : Finset (Die n)) → Bool, b = fun x => (Finset.notMem_empty x.1 x.2).elim :=
      fun b => funext fun x => (Finset.notMem_empty x.1 x.2).elim
    rw [Fintype.sum_eq_single (fun x => (Finset.notMem_empty x.1 x.2).elim) (fun b hb => (hb (huniq b)).elim)]
    simp
  | @insert d0 E' hd0 ih =>
    intro p f
    rw [avg_split p d0 f, ih (pin p d0 false) f, ih (pin p d0 true) f]
    let eB : (Bool × (E' → Bool)) ≃ (↥(insert d0 E') → Bool) :=
      { toFun := fun ⟨b0, b'⟩ x =>
          if h : x.1 = d0 then b0
          else b' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun b => (b ⟨d0, Finset.mem_insert_self d0 E'⟩,
          fun x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨b0, b'⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
          have hne : x ≠ d0 := fun h => hd0 (h ▸ hx); simp [hne])
        right_inv := fun b => funext fun ⟨x, hx⟩ => by
          dsimp only; split_ifs with h
          · subst x; rfl
          · rfl }
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
    have hside (b0 : Bool) :
        prob (p d0) b0 * ∑ b' : E' → Bool, (∏ d : E', prob (pin p d0 b0 d.1) (b' d)) *
          avg (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then 1 else 0) else pin p d0 b0 d) f =
        ∑ b' : E' → Bool, (∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d)) *
          avg (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then 1 else 0) else p d) f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b' _
      have hprod : ∏ d : ↥(insert d0 E'), prob (p d.1) (eB (b0, b') d) =
          prob (p d0) b0 * ∏ d : E', prob (pin p d0 b0 d.1) (b' d) := by
        let eOpt : Option E' ≃ ↥(insert d0 E') :=
          { toFun := fun o => match o with
              | none => ⟨d0, Finset.mem_insert_self d0 E'⟩
              | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
            invFun := fun d => if h : d.1 = d0 then none else some ⟨d.1, (Finset.mem_insert.mp d.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some x => have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2); simp [hne]
            right_inv := fun d => by
              dsimp only; split_ifs with h
              · exact Subtype.ext h.symm
              · rfl }
        rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
        congr 1
        · simp [eOpt, eB]
        · apply Finset.prod_congr rfl; intro x _
          have hne : x.1 ≠ d0 := fun h => hd0 (h ▸ x.2)
          simp [eOpt, eB, hne, hpin]
      have harg : (fun d => if h : d ∈ E' then (if b' ⟨d, h⟩ then (1 : I) else 0) else pin p d0 b0 d) =
          (fun d => if h : d ∈ insert d0 E' then (if eB (b0, b') ⟨d, h⟩ then (1 : I) else 0) else p d) := by
        funext d
        by_cases h1 : d ∈ E'
        · have hne : d ≠ d0 := fun h => hd0 (h ▸ h1)
          simp [h1, Finset.mem_insert_of_mem h1, eB, hne]
        · by_cases h2 : d = d0
          · subst h2; simp [h1, eB, hpin]
          · have hni : d ∉ insert d0 E' := by simp [h1, h2]
            simp [h1, hni, hpin, h2]
      rw [hprod, harg, mul_assoc]
    change prob (p d0) false * _ + prob (p d0) true * _ = _
    rw [hside false, hside true, add_comm]

/-- Lift a 7-player profile `(q7, t7)` into `n = 7 + 2k` players via an arbitrary injection `v : Fin 7 → Fin n`,
preserving `headPoly`/`tailPoly` and internal live edges! -/
lemma embed7_to_n {n k : ℕ} (h7k : n = 7 + 2 * k)
    (q7 : Die 7 → I) (t7 : Table 7) :
    ∃ (q : Die n → I) (t : Table n) (S : Finset (Fin n)),
      S.card = 7 ∧
      (liveIn q S).card = (live q7).card ∧
      (∀ bl : Bool, col q t S bl = avg q7 (fun z => ∏ i : Fin 7, face bl (t7 i fun d => z d.val))) := by
  classical
  let emb : Fin 7 ↪ Fin n := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S : Finset (Fin n) := Finset.univ.map emb
  have hS7 : S.card = 7 := by simp [S]
  let liftD (d : Die 7) : Die n := ⟨d.val.map emb, by rw [Finset.card_map]; exact d.property⟩
  have hlift_inj : Function.Injective liftD := fun d1 d2 h => Subtype.ext (by
    have := congrArg Subtype.val h; exact Finset.map_injective emb this)
  let q : Die n → I := fun d => if h : ∃ d7 : Die 7, liftD d7 = d then q7 h.choose else 0
  have hq_lift (d7 : Die 7) : q (liftD d7) = q7 d7 := by
    dsimp only [q]; rw [dif_pos ⟨d7, rfl⟩]; congr 1
    exact hlift_inj (Exists.choose_spec (⟨d7, rfl⟩ : ∃ x, liftD x = liftD d7))
  have hq_out (d : Die n) (hd : ¬ ∃ d7 : Die 7, liftD d7 = d) : q d = 0 := by
    dsimp only [q]; rw [dif_neg hd]
  have hlive_eq : liveIn q S = (live q7).map ⟨liftD, hlift_inj⟩ := by
    ext d; simp only [liveIn, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, mem_live]
    constructor
    · rintro ⟨⟨h0, h1⟩, hsub⟩
      by_cases hex : ∃ d7 : Die 7, liftD d7 = d
      · obtain ⟨d7, rfl⟩ := hex
        rw [hq_lift] at h0 h1
        exact ⟨d7, ⟨h0, h1⟩, rfl⟩
      · rw [hq_out d hex] at h0; norm_num at h0
    · rintro ⟨d7, ⟨h0, h1⟩, rfl⟩
      rw [hq_lift]
      refine ⟨⟨h0, h1⟩, fun x hx => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hlive_card : (liveIn q S).card = (live q7).card := by rw [hlive_eq, Finset.card_map]
  let t : Table n := fun x s =>
    if hx : x.val < 7 then
      let i : Fin 7 := ⟨x.val, hx⟩
      t7 i (fun d7 => s ⟨liftD d7.val, by
        simp only [liftD, Finset.mem_map]; exact ⟨i, d7.property, rfl⟩⟩)
    else 0
  refine ⟨q, t, S, hS7, hlive_card, fun bl => ?_⟩
  let E7 : Finset (Die 7) := Finset.univ
  let embD : Die 7 ↪ Die n := ⟨liftD, hlift_inj⟩
  let En : Finset (Die n) := E7.map embD
  have hmemD (d7 : Die 7) : liftD d7 ∈ En := Finset.mem_map.mpr ⟨d7, Finset.mem_univ d7, rfl⟩
  rw [col, avg_eq_sum_over_edges En q]
  let eE : (Outcome 7) ≃ (En → Bool) :=
    { toFun := fun z d => z (Finset.mem_map.mp d.2).choose
      invFun := fun b d7 => b ⟨liftD d7, hmemD d7⟩
      left_inv := fun z => funext fun d7 => by
        dsimp only; congr 1
        exact hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
      right_inv := fun b => funext fun ⟨d, hd⟩ => by
        dsimp only; congr 1; exact Subtype.ext (Finset.mem_map.mp hd).choose_spec.2 }
  rw [← Equiv.sum_comp eE]
  change ∑ b : Outcome 7, _ = ∑ z : Outcome 7, mass q7 z * ∏ i : Fin 7, face bl (t7 i fun d => z d.val)
  apply Finset.sum_congr rfl; intro b _
  have hmu : (∏ d : En, prob (q d.1) (eE b d)) = mass q7 b := by
    let eIdx : Die 7 ≃ En :=
      { toFun := fun d7 => ⟨liftD d7, hmemD d7⟩
        invFun := fun d => (Finset.mem_map.mp d.2).choose
        left_inv := fun d7 => hlift_inj (Finset.mem_map.mp (hmemD d7)).choose_spec.2
        right_inv := fun d => Subtype.ext (Finset.mem_map.mp d.2).choose_spec.2 }
    rw [← Equiv.prod_comp eIdx]; unfold mass
    apply Finset.prod_congr rfl; intro d7 _
    have hv : eE b (eIdx d7) = b d7 := congrFun (eE.left_inv b) d7
    change prob (q (liftD d7)) (eE b (eIdx d7)) = prob (q7 d7) (b d7)
    rw [hq_lift, hv]
  let qB : Die n → I := fun d => if h : d ∈ En then (if eE b ⟨d, h⟩ then 1 else 0) else q d
  have havg_b : avg qB (fun z => unanimous t S bl z) = ∏ i : Fin 7, face bl (t7 i fun d => b d.val) := by
    have hsupp : ∀ z : Outcome n, 0 < mass qB z → ∀ d7 : Die 7, z (liftD d7) = b d7 := by
      intro z hz d7
      have hmem : liftD d7 ∈ En := hmemD d7
      have hs := support.mp hz (liftD d7)
      dsimp only [qB] at hs; rw [dif_pos hmem] at hs
      have hv : eE b ⟨liftD d7, hmem⟩ = b d7 := congrFun (eE.left_inv b) d7
      rw [hv] at hs
      cases h1 : b d7 <;> cases h2 : z (liftD d7) <;> simp [h1, h2, prob] at hs ⊢
    change ∑ z : Outcome n, mass qB z * unanimous t S bl z = _
    have hsum : ∑ z : Outcome n, mass qB z * unanimous t S bl z =
        ∑ z : Outcome n, mass qB z * (∏ i : Fin 7, face bl (t7 i fun d => b d.val)) := by
      apply Finset.sum_congr rfl; intro z _
      rcases (mass_good qB z).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        unfold unanimous; dsimp only [S]; rw [Finset.prod_map]
        apply Finset.prod_congr rfl; intro i _
        apply congrArg (face bl)
        dsimp only [t, emb, Function.Embedding.coeFn_mk]; rw [dif_pos (show (emb i).val < 7 from i.isLt)]
        apply congrArg (t7 i); funext d7; exact hsupp z hpos d7.val
    rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome n, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
  rw [hmu, havg_b]

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
