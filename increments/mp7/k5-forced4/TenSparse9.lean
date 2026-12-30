import TwelveCore
import NineFinal
import MaskValue
import OrbitPay

/-! # Sparse-9 Contradiction, Flexible `Can`, and Order-9 Extraction for `K₅ + K₂`

1. `sparse9_contradiction`: Any 5-player `(q, u)` with `(live q).card ≤ 9` and an isolated
   pair `a : I` achieving `value 7 ≤ min (a * col q u univ true) ((1 - a) * col q u univ false)`
   contradicts `Least p t (value 7) w`, `(live p).card = 11`, and `¬IsGreatest (groupPairsValues 2) (value 7)`.
2. `can_of_flex`: Extends `MaskValue.Proof` (`.wire`, `.merge`, `.order`) to `Can ten` after
   gluing a pair `i ≠ j` (closes `id = 9474`).
3. `order9_sound`: Proves `q u ≤ q l` whenever `option u l fH H` / `option u l fT T` admits a
   `sparse9` `MaskValue.Proof` (closes all 46 order inequalities for `9710, 9668, 9673, 9667`). -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSparse9
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
open Bundles.Masks (Layout Idx X Tuple Proof read assemble assembly same option option_moves
  option_mono upward mono_of_upward verify proper valid touches View cut_sound legal
  Can Supports Present ten present10)
open Bundles.Profile (Rows turn twist twist_avg rev probability)
open Seven.DenseFive (Pattern decoded)
noncomputable section

/-! ## 1. Support-preserving `pure_witness` on a fixed live die set `S` -/

private lemma sorted_indep {n : ℕ} (d e : Die n) (hne : d ≠ e) {q : Global n}
    (hind : ∀ i u t, q i (fresh e (u, t)) = q i u) :
    ∀ i u t, sorted d q i (fresh e (u, t)) = sorted d q i u := by
  intro i u t
  by_cases hi : i ∈ d.val
  · have have_eq : ave d (q i) (fresh e (u, t)) = ave d (q i) u := by
      unfold ave
      congr 1; funext s
      have hcomm : fresh d (fresh e (u, t), s) = fresh e (fresh d (u, s), t) := by
        funext x; unfold fresh
        by_cases hx : x = d
        · subst hx; simp [hne]
        · by_cases hx2 : x = e
          · subst hx2; simp [hx]
          · simp [hx, hx2]
      rw [hcomm, hind]
    have hval : fresh e (u, t) d = u d := by simp [fresh, hne]
    simp only [sorted, if_pos hi, have_eq, hval]
  · simp only [sorted, if_neg hi]
    exact hind i u t

private lemma sort_all_indep {n : ℕ} (S T : Finset (Die n)) (hdisj : Disjoint S T)
    (q : Global n) (hm : ∀ i, Measurable (q i)) (hv : Visible q)
    (hind : ∀ e ∈ T, ∀ i u t, q i (fresh e (u, t)) = q i u) :
    ∃ r : Global n, (∀ i, Measurable (r i)) ∧ Visible r ∧ IncOn S r ∧ PureOn S r ∧
      (∀ e ∈ T, ∀ i u t, r i (fresh e (u, t)) = r i u) ∧
      (∀ s, eventValue s q ≤ eventValue s r) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨q, hm, hv, ?_, by simp [PureOn], hind, fun _ => le_rfl⟩
    intro i u v _ h
    have he : u = v := funext fun d => h d (Finset.notMem_empty _)
    rw [he]
  | @insert d S hd ih =>
    have hdisj' : Disjoint S T := Finset.disjoint_of_subset_left (Finset.subset_insert d S) hdisj
    have hdT : d ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self d S)
    obtain ⟨r, hr, hv', hs, hp, hind', hg⟩ := ih hdisj'
    refine ⟨sorted d r, sorted_meas d hr, sorted_visible d hv', sorted_inc d hv' hs hr,
      sorted_pure d hp, ?_, fun s => (hg s).trans (sorted_gain d hr hv' s)⟩
    intro e he
    exact sorted_indep d e (fun h => hdT (h ▸ he)) (hind' e he)

private lemma eq_of_indep_on {n : ℕ} {S : Finset (Die n)} {r : Global n}
    (hind : ∀ e, e ∉ S → ∀ i u t, r i (fresh e (u, t)) = r i u)
    {u v : Ω n} (h : ∀ d ∈ S, u d = v d) (i : Fin n) : r i u = r i v := by
  classical
  have hgen : ∀ (A : Finset (Die n)) (w : Ω n),
      (∀ d, d ∉ A → w d = v d) → (∀ d ∈ A, d ∉ S) → r i w = r i v := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro w hw _
      have : w = v := funext fun d => hw d (Finset.notMem_empty d)
      rw [this]
    | @insert e A he ih =>
      intro w hw hAS
      have heS : e ∉ S := hAS e (Finset.mem_insert_self e A)
      have hstep : r i w = r i (fresh e (w, v e)) := (hind e heS i w (v e)).symm
      rw [hstep]
      apply ih (fresh e (w, v e))
      · intro d hd
        unfold fresh
        by_cases hde : d = e
        · subst hde; simp
        · simp [hde, hw d (by simp [hde, hd])]
      · intro d hd; exact hAS d (Finset.mem_insert_of_mem hd)
  exact hgen Sᶜ u (fun d hd => h d (by simpa using hd)) (fun d hd => by simpa using hd)

private lemma ae_not_le_zero {n : ℕ} (d : Die n) :
    ∀ᵐ u ∂diceLaw n, ¬(u d ≤ (0 : I)) := by
  have hnull : (diceLaw n) {u : Ω n | u d ≤ (0 : I)} = 0 := by
    have hsub : {u : Ω n | u d ≤ (0 : I)} = (fun u : Ω n => u d) ⁻¹' {(0 : I)} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => Subtype.ext (le_antisymm h (u d).property.1), fun h => h.le⟩
    rw [hsub]
    have hmap : Measure.map (fun u : Ω n => u d) (diceLaw n) = volume := by
      unfold diceLaw
      exact (measurePreserving_eval (fun _ : Die n => (volume : Measure I)) d).map_eq
    have hmeas : MeasurableSet ({(0 : I)} : Set I) := isClosed_singleton.measurableSet
    rw [← Measure.map_apply (measurable_pi_apply d) hmeas, hmap]
    have h0 : (volume : Measure I) {(0 : I)} = (volume : Measure ℝ).comap (Subtype.val : I → ℝ) (Subtype.val ⁻¹' ({(0 : ℝ)} : Set ℝ)) := by
      change (volume : Measure ℝ).comap (Subtype.val : I → ℝ) {(0 : I)} = _
      congr 1; ext x; exact Subtype.ext_iff
    rw [h0, MeasureTheory.Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs) _
      ((isClosed_singleton.measurableSet).preimage continuous_subtype_val.measurable)]
    have himg : Subtype.val '' (Subtype.val ⁻¹' ({(0 : ℝ)} : Set ℝ) : Set I) = {(0 : ℝ)} := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨0, le_rfl, zero_le_one⟩, rfl, hx.symm⟩⟩
    rw [himg, Real.volume_singleton]
  exact ae_iff.mpr (by simpa using hnull)

private lemma pure_witness_on {n : ℕ} (S : Finset (Die n))
    (hdeg : ∀ i : Fin n, ∃ d ∈ S, i ∈ d.val)
    {p : Die n → I} {t : Table n} {b : ℝ}
    (hlive : live p ⊆ S)
    (hpay : b < min (headPoly p t) (tailPoly p t)) :
    ∃ (p' : Die n → I) (t' : Table n),
      Admissible t' ∧ (∀ d, d ∉ S → p' d = 0) ∧ b < min (headPoly p' t') (tailPoly p' t') := by
  classical
  let q₀ : Global n := fun i u =>
    t i (fun d => if d.1 ∈ S then (if u d.1 ≤ p d.1 then true else false)
                  else (if p d.1 = 1 then true else false))
  have hq₀_meas : ∀ i, Measurable (q₀ i) := by
    intro i
    have hf : Measurable (fun u : Ω n => (fun d : SeenDie n i =>
        if d.1 ∈ S then (if u d.1 ≤ p d.1 then true else false)
        else (if p d.1 = 1 then true else false))) := by
      refine measurable_pi_lambda _ fun d => ?_
      by_cases hd : d.1 ∈ S
      · simp only [hd, ↓reduceIte]
        exact Measurable.ite (measurableSet_le (measurable_pi_apply d.1) measurable_const)
          measurable_const measurable_const
      · simp only [hd, ↓reduceIte]; exact measurable_const
    exact Measurable.of_discrete.comp hf
  have hq₀_vis : Visible q₀ := by
    intro i u v huv
    dsimp only [q₀]; congr 1; funext d
    by_cases hd : d.1 ∈ S
    · simp [hd, huv d.1 d.2]
    · simp [hd]
  have hq₀_ind : ∀ e ∈ Sᶜ, ∀ i u s, q₀ i (fresh e (u, s)) = q₀ i u := by
    intro e he i u s
    have heS : e ∉ S := by simpa using he
    dsimp only [q₀]; congr 1; funext d
    by_cases hd : d.1 ∈ S
    · have hne : d.1 ≠ e := fun h => heS (h ▸ hd)
      simp [hd, fresh, hne]
    · simp [hd]
  have hq₀_ae : ∀ᵐ u ∂diceLaw n, ∀ i, q₀ i u = bprofile p t i (fun d => u d.1) := by
    have hall : ∀ᵐ u ∂diceLaw n, ∀ d : Die n, d ∉ S → ¬(u d ≤ (0 : I)) := by
      rw [ae_all_iff]; intro d
      by_cases hd : d ∈ S
      · exact Filter.Eventually.of_forall (fun _ h => absurd hd h)
      · exact (ae_not_le_zero d).mono (fun u hu _ => hu)
    filter_upwards [hall] with u hu i
    dsimp only [q₀, bprofile]; congr 1; funext d
    by_cases hd : d.1 ∈ S
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hnotlive : d.1 ∉ live p := fun h => hd (hlive h)
      have h01 : p d.1 = 0 ∨ p d.1 = 1 := by
        simp only [mem_live, not_and_or, not_lt] at hnotlive
        rcases hnotlive with h0 | h1
        · left; exact Subtype.ext (le_antisymm h0 (p d.1).property.1)
        · right; exact Subtype.ext (le_antisymm (p d.1).property.2 h1)
      rcases h01 with h0 | h1
      · have hne : ¬(u d.1 ≤ (0 : I)) := hu d.1 hd
        rw [h0, if_neg (by norm_num : (0 : I) ≠ 1), if_neg hne]
      · have hle : u d.1 ≤ (1 : I) := (u d.1).property.2
        rw [h1, if_pos rfl, if_pos hle]
  have hevT : eventValue true q₀ = headPoly p t := by
    unfold eventValue
    have hcongr : (fun u => ∏ i, face true (q₀ i u)) =ᵐ[diceLaw n]
        (fun u => ∏ i, (bprofile p t i (fun d => u d.1) : ℝ)) := by
      filter_upwards [hq₀_ae] with u hu
      exact Finset.prod_congr rfl fun i _ => by rw [hu i]; rfl
    rw [integral_congr_ae hcongr]
    exact head_eq p t
  have hevF : eventValue false q₀ = tailPoly p t := by
    unfold eventValue
    have hcongr : (fun u => ∏ i, face false (q₀ i u)) =ᵐ[diceLaw n]
        (fun u => ∏ i, (1 - (bprofile p t i (fun d => u d.1) : ℝ))) := by
      filter_upwards [hq₀_ae] with u hu
      exact Finset.prod_congr rfl fun i _ => by rw [hu i]; rfl
    rw [integral_congr_ae hcongr]
    exact tail_eq p t
  obtain ⟨r, hr, vr, ir, pr, rind, gain⟩ := sort_all_indep S Sᶜ disjoint_compl_right q₀ hq₀_meas hq₀_vis hq₀_ind
  have hH : b < eventValue true r := (lt_min_iff.mp hpay).1.trans_le (hevT ▸ gain true)
  have hT : b < eventValue false r := (lt_min_iff.mp hpay).2.trans_le (hevF ▸ gain false)
  obtain ⟨a, _, hs, _, hH', hT'⟩ := compress S
    (f := fun u => ∏ i, face true (r i u)) (g := fun u => ∏ i, face false (r i u))
    (Finset.measurable_prod _ fun i _ => (face_meas true).comp (hr i))
    (Finset.measurable_prod _ fun i _ => (face_meas false).comp (hr i))
    (fun u => unit_prod fun i => face_range true (r i u))
    (fun u => unit_prod fun i => face_range false (r i u)) hH hT
  have hS_spec : ∀ d : Die n, ∃ (pd xd yd : I), yd ≤ xd ∧
      (d ∈ S → a d = choose pd xd yd) ∧ (d ∉ S → pd = 0) := by
    intro d
    by_cases hd : d ∈ S
    · obtain ⟨pd, xd, yd, hxy, ha⟩ := hs d hd
      exact ⟨pd, xd, yd, hxy, fun _ => ha, fun h => absurd hd h⟩
    · exact ⟨0, 0, 0, le_rfl, fun h => absurd h hd, fun _ => rfl⟩
  choose p' x y hxy hchoose hp0 using hS_spec
  let t' : Table n := fun i z => r i (fill i x y z)
  have rind' : ∀ e, e ∉ S → ∀ i u s, r i (fresh e (u, s)) = r i u :=
    fun e he => rind e (by simpa using he)
  have had : Admissible t' := by
    constructor
    · intro i z₁ z₂ hz
      let u₁ := fill i x y z₁
      let u₂ := fill i x y z₂
      let u₂' : Ω n := fun d => if d ∈ S then u₂ d else u₁ d
      have hu2 : r i u₂ = r i u₂' := eq_of_indep_on rind' (fun d hd => by simp [u₂', hd]) i
      rw [show t' i z₁ = r i u₁ from rfl, show t' i z₂ = r i u₂ from rfl, hu2]
      apply ir i u₁ u₂'
      · intro d
        by_cases hd : d ∈ S
        · simp only [u₂', hd, ↓reduceIte]; exact fill_mono i hxy hz d
        · simp [u₂', hd]
      · intro d hd; simp [u₂', hd]
    · intro i z
      obtain ⟨d, hdS, hid⟩ := hdeg i
      exact pr d hdS i hid (fill i x y z)
  have hbp (i : Fin n) (u : Ω n) : bprofile p' t' i (fun d => u d.1) = r i (reindex a u) := by
    dsimp only [bprofile, t']
    have h1 : r i (fill i x y (fun d => if u d.1 ≤ p' d.1 then true else false)) =
        r i (fun d => if d ∈ S then fill i x y (fun d => if u d.1 ≤ p' d.1 then true else false) d else reindex a u d) :=
      eq_of_indep_on rind' (fun d hd => by simp [hd]) i
    rw [h1]
    apply vr
    intro d hid
    by_cases hd : d ∈ S
    · simp only [hd, ↓reduceIte, fill, dif_pos hid, reindex, hchoose d hd, choose]
      by_cases hle : u d ≤ p' d <;> simp [hle]
    · simp [hd]
  refine ⟨p', t', had, hp0, ?_⟩
  rw [← head_eq, ← tail_eq]
  unfold probAllHeads probAllTails
  simp only [hbp]
  exact lt_min_iff.mpr ⟨hH', hT'⟩

/-! ## 2. `sparse9_contradiction`: 5 players on ≤ 9 dice + 1 isolated pair contradicts `Least` at 11 dice -/

private lemma exists_live_incident_of_card_eq_nine {q : Die 5 → I} (h9 : (live q).card = 9)
    (i : Fin 5) : ∃ d ∈ live q, i ∈ d.val := by
  by_contra! hall
  have hsub : live q ⊆ Finset.univ.filter (fun d : Die 5 => i ∉ d.val) := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, hall d hd⟩
  have hcard : (Finset.univ.filter (fun d : Die 5 => i ∉ d.val)).card = 6 := by
    fin_cases i <;> decide
  have := Finset.card_le_card hsub
  omega

theorem sparse9_contradiction {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    {q : Die 5 → I} {u : Table 5} (hq9 : (live q).card ≤ 9) (a : I)
    (hpay : value 7 ≤ min ((a : ℝ) * SignedPair.col q u Finset.univ true)
      ((1 - (a : ℝ)) * SignedPair.col q u Finset.univ false)) : False := by
  obtain ⟨wc, hwc, _, _⟩ := threshold_interval
  have hv : wc < value 7 := (seven_lower hwc.1).lt_of_ne (fun h => hn (h ▸ hwc))
  by_cases h8 : (live q).card ≤ 8
  · have h5 := EightFive.five_binary (t := u) (k := 1) h8 a hwc
    rw [pow_one, pow_one] at h5
    have hcolT : SignedPair.col q u Finset.univ true = headPoly q u := rfl
    have hcolF : SignedPair.col q u Finset.univ false = tailPoly q u := rfl
    rw [hcolT, hcolF] at hpay
    linarith
  have h9 : (live q).card = 9 := by omega
  classical
  let emb : Fin 5 ↪ Fin 7 := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let U : Finset (Fin 7) := Finset.univ.map emb
  let dPair : Die 7 := ⟨{(5 : Fin 7), (6 : Fin 7)}, by decide⟩
  have hdisj : Disjoint dPair.val U := by
    rw [Finset.disjoint_left]
    intro x hx hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hU
    simp only [dPair, Finset.mem_insert, Finset.mem_singleton] at hx
    have hi := i.isLt; rcases hx with hx | hx <;> (have hval : (emb i).val = _ := congrArg Fin.val hx; change i.val = _ at hval; omega)
  have huniv : dPair.val ∪ U = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    fin_cases x
    · exact Or.inr (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨1, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨2, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨3, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨4, Finset.mem_univ _, rfl⟩)
    · exact Or.inl (by simp [dPair])
    · exact Or.inl (by simp [dPair])
  let liftD (d : Die 5) : Die 7 := ⟨d.val.map emb, by rw [Finset.card_map]; exact d.property⟩
  have hlift_inj : Function.Injective liftD := fun d1 d2 h => Subtype.ext (by
    exact Finset.map_injective emb (congrArg Subtype.val h))
  let qBase : Die 7 → I := fun d => if h : ∃ d₀ : Die 5, liftD d₀ = d then q h.choose else 0
  have hqBase_lift (d₀ : Die 5) : qBase (liftD d₀) = q d₀ := by
    dsimp only [qBase]; rw [dif_pos ⟨d₀, rfl⟩]; congr 1
    exact hlift_inj (Exists.choose_spec (⟨d₀, rfl⟩ : ∃ x, liftD x = liftD d₀))
  have hqBase_out (d : Die 7) (hd : ¬∃ d₀ : Die 5, liftD d₀ = d) : qBase d = 0 := by
    dsimp only [qBase]; rw [dif_neg hd]
  let uBase : Table 7 := fun x s =>
    if hx : x.val < 5 then
      u ⟨x.val, hx⟩ (fun e => s ⟨liftD e.1, Finset.mem_map.mpr ⟨⟨x.val, hx⟩, e.2, rfl⟩⟩)
    else 0
  have hcol_embed (bl : Bool) : SignedPair.col qBase uBase U bl = SignedPair.col q u Finset.univ bl := by
    let embD : Die 5 ↪ Die 7 := ⟨liftD, hlift_inj⟩
    let En : Finset (Die 7) := Finset.univ.map embD
    have hmemD (d₀ : Die 5) : liftD d₀ ∈ En := Finset.mem_map.mpr ⟨d₀, Finset.mem_univ d₀, rfl⟩
    rw [SignedPair.col, EightEdge7.avg_eq_sum_over_edges En qBase]
    let eE : Outcome 5 ≃ (En → Bool) :=
      { toFun := fun z d => z (Finset.mem_map.mp d.2).choose
        invFun := fun b d₀ => b ⟨liftD d₀, hmemD d₀⟩
        left_inv := fun z => funext fun d₀ => by
          dsimp only; congr 1
          exact hlift_inj (Finset.mem_map.mp (hmemD d₀)).choose_spec.2
        right_inv := fun b => funext fun ⟨d, hd⟩ => by
          dsimp only; congr 1; exact Subtype.ext (Finset.mem_map.mp hd).choose_spec.2 }
    rw [← Equiv.sum_comp eE]
    change ∑ b : Outcome 5, _ = ∑ z : Outcome 5, mass q z * ∏ i : Fin 5, face bl (u i fun d => z d.val)
    apply Finset.sum_congr rfl; intro b _
    have hmu : (∏ d : En, prob (qBase d.1) (eE b d)) = mass q b := by
      let eIdx : Die 5 ≃ En :=
        { toFun := fun d₀ => ⟨liftD d₀, hmemD d₀⟩
          invFun := fun d => (Finset.mem_map.mp d.2).choose
          left_inv := fun d₀ => hlift_inj (Finset.mem_map.mp (hmemD d₀)).choose_spec.2
          right_inv := fun d => Subtype.ext (Finset.mem_map.mp d.2).choose_spec.2 }
      rw [← Equiv.prod_comp eIdx]; unfold mass
      apply Finset.prod_congr rfl; intro d₀ _
      have hv' : eE b (eIdx d₀) = b d₀ := congrFun (eE.left_inv b) d₀
      change prob (qBase (liftD d₀)) (eE b (eIdx d₀)) = prob (q d₀) (b d₀)
      rw [hqBase_lift, hv']
    let qB : Die 7 → I := fun d => if h : d ∈ En then (if eE b ⟨d, h⟩ then 1 else 0) else qBase d
    have havg_b : avg qB (fun z => SignedPair.unanimous uBase U bl z) =
        ∏ i : Fin 5, face bl (u i fun d => b d.val) := by
      have hsupp : ∀ z : Outcome 7, 0 < mass qB z → ∀ d₀ : Die 5, z (liftD d₀) = b d₀ := by
        intro z hz d₀
        have hmem : liftD d₀ ∈ En := hmemD d₀
        have hs := support.mp hz (liftD d₀)
        dsimp only [qB] at hs; rw [dif_pos hmem] at hs
        have hv' : eE b ⟨liftD d₀, hmem⟩ = b d₀ := congrFun (eE.left_inv b) d₀
        rw [hv'] at hs
        cases h1 : b d₀ <;> cases h2 : z (liftD d₀) <;> simp [h1, h2, prob] at hs ⊢
      change ∑ z : Outcome 7, mass qB z * SignedPair.unanimous uBase U bl z = _
      have hsum : ∑ z : Outcome 7, mass qB z * SignedPair.unanimous uBase U bl z =
          ∑ z : Outcome 7, mass qB z * (∏ i : Fin 5, face bl (u i fun d => b d.val)) := by
        apply Finset.sum_congr rfl; intro z _
        rcases (mass_good qB z).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · congr 1
          unfold SignedPair.unanimous; dsimp only [U]; rw [Finset.prod_map]
          apply Finset.prod_congr rfl; intro i _
          apply congrArg (face bl)
          dsimp only [uBase, emb, Function.Embedding.coeFn_mk]
          rw [dif_pos (show (emb i).val < 5 from i.isLt)]
          apply congrArg (u i); funext d₀; exact hsupp z hpos d₀.val
      rw [hsum, ← Finset.sum_mul, show ∑ z : Outcome 7, mass qB z = 1 by simpa [avg] using avg_one qB, one_mul]
    rw [hmu, havg_b]
  let p7 : Die 7 → I := Function.update qBase dPair a
  let t7 : Table 7 := SignedPair.copy uBase dPair
  have hhead7 : headPoly p7 t7 = (a : ℝ) * SignedPair.col q u Finset.univ true := by
    have h1 := SignedPair.pair_copy qBase uBase a hdisj true
    rw [huniv, hcol_embed] at h1
    exact h1
  have htail7 : tailPoly p7 t7 = (1 - (a : ℝ)) * SignedPair.col q u Finset.univ false := by
    have h1 := SignedPair.pair_copy qBase uBase a hdisj false
    rw [huniv, hcol_embed] at h1
    exact h1
  let S : Finset (Die 7) := insert dPair ((live q).map ⟨liftD, hlift_inj⟩)
  have hS_card : S.card ≤ 10 := by
    calc S.card ≤ ((live q).map ⟨liftD, hlift_inj⟩).card + 1 := Finset.card_insert_le _ _
      _ = (live q).card + 1 := by rw [Finset.card_map]
      _ = 10 := by omega
  have hlive7 : live p7 ⊆ S := by
    intro d hd
    by_cases hdp : d = dPair
    · subst hdp; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hd' : d ∈ live qBase := by
        simp only [mem_live, p7, Function.update_of_ne hdp] at hd ⊢; exact hd
      by_cases hex : ∃ d₀ : Die 5, liftD d₀ = d
      · obtain ⟨d₀, rfl⟩ := hex
        rw [mem_live, hqBase_lift] at hd'
        exact Finset.mem_map.mpr ⟨d₀, mem_live.mpr hd', rfl⟩
      · rw [mem_live, hqBase_out d hex] at hd'; norm_num at hd'
  have hdeg7 : ∀ i : Fin 7, ∃ d ∈ S, i ∈ d.val := by
    intro i
    by_cases hi : i.val < 5
    · obtain ⟨d₀, hd₀, hid₀⟩ := exists_live_incident_of_card_eq_nine h9 ⟨i.val, hi⟩
      refine ⟨liftD d₀, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨d₀, hd₀, rfl⟩), ?_⟩
      exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, hid₀, Fin.ext rfl⟩
    · refine ⟨dPair, Finset.mem_insert_self _ _, ?_⟩
      fin_cases i <;> simp_all [dPair]
  let K : Set (Param 7) := {z | Admissible z.2 ∧ ∀ d, d ∉ S → z.1 d = 0}
  have hK_closed : IsClosed K := by
    have hK_eq : K = {z : Param 7 | Admissible z.2} ∩
        ⋂ (d : Die 7) (_ : d ∉ S), {z : Param 7 | z.1 d = 0} := by
      ext z; simp [K]
    rw [hK_eq]
    refine (admissible_closed 7).inter (isClosed_iInter fun d => isClosed_iInter fun _ => ?_)
    exact isClosed_eq ((continuous_apply d).comp continuous_fst) continuous_const
  have hK_ne : K.Nonempty := ⟨(fun _ => 0, fun _ _ => 0),
    ⟨fun _ _ _ _ => le_rfl, fun _ _ => Or.inl rfl⟩, fun _ _ => rfl⟩
  obtain ⟨x0, hx0, hmax⟩ := hK_closed.isCompact.exists_isMaxOn hK_ne score_cont.continuousOn
  have hx0_live : (live x0.1).card < (live p).card := by
    have hsub : live x0.1 ⊆ S := by
      intro d hd
      by_contra hnot
      have h0 := hx0.2 d hnot
      rw [mem_live, h0] at hd; norm_num at hd
    calc (live x0.1).card ≤ S.card := Finset.card_le_card hsub
      _ ≤ 10 := hS_card
      _ < (live p).card := by omega
  have hlt : score x0 < value 7 := ht.minimal x0.1 hx0_live x0.2 hx0.1
  have hpay7 : score x0 < min (headPoly p7 t7) (tailPoly p7 t7) := by
    rw [hhead7, htail7]; exact hlt.trans_le hpay
  obtain ⟨p', t', had', hp0', hgt⟩ := pure_witness_on S hdeg7 hlive7 hpay7
  have hmem : (p', t') ∈ K := ⟨had', hp0'⟩
  exact (not_lt.mpr (hmax hmem)) hgt

/-! ## 3. Flexible `Can` (`CanFlex`, closes `id = 9474`) and `Order9` (closes all 46 order pairs) -/

def small9 (v : View) : Prop :=
  (Finset.univ.filter fun j : Idx => ∃ i : Fin 5, touches (v i) j = true).card ≤ 9

instance (v : View) : Decidable (small9 v) := by unfold small9; infer_instance

def sparse9 : Proof → Bool
  | .wire a b c d e => decide (small9 ![a, b, c, d, e])
  | .merge _ _ s l r u v => sparse9 s && sparse9 l && sparse9 r && sparse9 u && sparse9 v
  | .order _ _ _ _ _ _ l r => sparse9 l && sparse9 r

def Earns9 (F G : Bundles.Kernel Idx) : Prop :=
  ∀ p, ∃ (q : Bundles.Bias (Die 5)) (u : Table 5), (live q).card ≤ 9 ∧
    Bundles.avg p F ≤ SignedPair.col q u Finset.univ true ∧
    Bundles.avg p G ≤ SignedPair.col q u Finset.univ false

def EarnsAny (F G : Bundles.Kernel Idx) : Prop :=
  ∀ p, ∃ (q : Bundles.Bias (Die 5)) (u : Table 5),
    Bundles.avg p F ≤ SignedPair.col q u Finset.univ true ∧
    Bundles.avg p G ≤ SignedPair.col q u Finset.univ false

private lemma extend9 {v : View} (h : proper v = true) (hs : small9 v) :
    ∃ e : Idx → Die 5, (Finset.univ.image e).card ≤ 9 ∧
      ∀ j i, touches (v i) j = true → i ∈ (e j).val := by
  obtain ⟨u, hu⟩ := legal h
  let S := Finset.univ.filter fun j : Idx => ∃ i, touches (v i) j = true
  have hc : S.card ≤ 9 := hs
  obtain ⟨D, hd, _, hne⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hc (by simp)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  let e := fun j => if j ∈ S then u j else u i
  have hb : Finset.univ.image e ⊆ D.image u := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases h' : j ∈ S
    · exact Finset.mem_image.mpr ⟨j, hd h', by simp [e, h']⟩
    · exact Finset.mem_image.mpr ⟨i, hi, by simp [e, h']⟩
  refine ⟨e, (Finset.card_le_card hb).trans (Finset.card_image_le.trans_eq hne), ?_⟩
  intro k x hx
  have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩
  simpa only [e, if_pos hk] using hu k x hx

private lemma sparse9_leaf {H T : ℕ} {v : View} (h : valid v H T = true) (hs : small9 v)
    (hf : Monotone (read H)) : Earns9 (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨u, hsmall, hu⟩ := extend9 h0 hs
  have hc (i : Fin 5) : Bundles.Masks.cut H T (v i) = true := by
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  have he : Bundles.Resolves u Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
    intro x y hx hy i _
    have hX : read H x = true := by by_contra hn; simp [Bundles.ind, hn] at hx
    have hY : read T y = true := by by_contra hn; simp [Bundles.ind, hn] at hy
    obtain ⟨j, hj, hx, hy⟩ := cut_sound (hc i) hf x y hX hY
    exact ⟨j, hu _ _ hj, by simp [hx, hy]⟩
  intro p
  have hb (m : ℕ) (x : X) : (Bundles.ind ∘ read m) x ≤ 1 := by
    cases hx : read m x <;> simp [Bundles.ind, hx]
  obtain ⟨q, t, hq, hH, hT⟩ := Bundles.rewire p he (hb _) (hb _)
  exact ⟨q, t, (Finset.card_le_card hq).trans hsmall, hH, hT⟩

private lemma any_leaf {H T : ℕ} {v : View} (h : valid v H T = true)
    (hf : Monotone (read H)) : EarnsAny (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  simp only [valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨u, hu⟩ := legal h0
  have hc (i : Fin 5) : Bundles.Masks.cut H T (v i) = true := by
    fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  have he : Bundles.Resolves u Finset.univ (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
    intro x y hx hy i _
    have hX : read H x = true := by by_contra hn; simp [Bundles.ind, hn] at hx
    have hY : read T y = true := by by_contra hn; simp [Bundles.ind, hn] at hy
    obtain ⟨j, hj, hx, hy⟩ := cut_sound (hc i) hf x y hX hY
    exact ⟨j, hu _ _ hj, by simp [hx, hy]⟩
  intro p
  have hb (m : ℕ) (x : X) : (Bundles.ind ∘ read m) x ≤ 1 := by
    cases hx : read m x <;> simp [Bundles.ind, hx]
  obtain ⟨q, t, _, hH, hT⟩ := Bundles.rewire p he (hb _) (hb _)
  exact ⟨q, t, hH, hT⟩

private lemma earns9_step {F G : Bundles.Kernel Idx} (i j : Idx) (h : i ≠ j) (hf : Monotone F)
    (hs : Earns9 (F ∘ Bundles.Ordered.equal i j) (G ∘ Bundles.Ordered.equal i j))
    (hl : ∀ b, Earns9 (F ∘ Bundles.Ordered.setBit i b) (G ∘ Bundles.Ordered.setBit i b))
    (hr : ∀ b, Earns9 (F ∘ Bundles.Ordered.setBit j b) (G ∘ Bundles.Ordered.setBit j b)) :
    Earns9 F G := by
  intro p
  rcases Bundles.Ordered.pair p h hf G with ⟨a, h1, h2⟩ | ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · obtain ⟨q, t, hq, h3, h4⟩ := hs (Function.update p i a)
    exact ⟨q, t, hq, h1.trans h3, h2.trans h4⟩
  · obtain ⟨q, t, hq, h3, h4⟩ := hr b (Function.update p i a)
    exact ⟨q, t, hq, h1.trans h3, h2.trans h4⟩
  · obtain ⟨q, t, hq, h3, h4⟩ := hl b (Function.update p j a)
    exact ⟨q, t, hq, h1.trans h3, h2.trans h4⟩

private lemma earns9_order {A B C D U V : X → Bool} (i j : Idx)
    (h1 : Bundles.Moves i j A C) (h2 : Bundles.Moves i j B D)
    (h3 : Bundles.Moves j i A U) (h4 : Bundles.Moves j i B V)
    (hl : Earns9 (Bundles.ind ∘ C) (Bundles.ind ∘ D))
    (hr : Earns9 (Bundles.ind ∘ U) (Bundles.ind ∘ V)) :
    Earns9 (Bundles.ind ∘ A) (Bundles.ind ∘ B) := by
  intro p
  rcases le_total (p j : ℝ) (p i : ℝ) with hji | hij
  · obtain ⟨q, t, hq, hc, hd⟩ := hl p
    exact ⟨q, t, hq, (Bundles.moves_le hji h1).trans hc, (Bundles.moves_le hji h2).trans hd⟩
  · obtain ⟨q, t, hq, hu, hv⟩ := hr p
    exact ⟨q, t, hq, (Bundles.moves_le hij h3).trans hu, (Bundles.moves_le hij h4).trans hv⟩

private lemma earnsAny_step {F G : Bundles.Kernel Idx} (i j : Idx) (h : i ≠ j) (hf : Monotone F)
    (hs : EarnsAny (F ∘ Bundles.Ordered.equal i j) (G ∘ Bundles.Ordered.equal i j))
    (hl : ∀ b, EarnsAny (F ∘ Bundles.Ordered.setBit i b) (G ∘ Bundles.Ordered.setBit i b))
    (hr : ∀ b, EarnsAny (F ∘ Bundles.Ordered.setBit j b) (G ∘ Bundles.Ordered.setBit j b)) :
    EarnsAny F G := by
  intro p
  rcases Bundles.Ordered.pair p h hf G with ⟨a, h1, h2⟩ | ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · obtain ⟨q, t, h3, h4⟩ := hs (Function.update p i a)
    exact ⟨q, t, h1.trans h3, h2.trans h4⟩
  · obtain ⟨q, t, h3, h4⟩ := hr b (Function.update p i a)
    exact ⟨q, t, h1.trans h3, h2.trans h4⟩
  · obtain ⟨q, t, h3, h4⟩ := hl b (Function.update p j a)
    exact ⟨q, t, h1.trans h3, h2.trans h4⟩

private lemma earnsAny_order {A B C D U V : X → Bool} (i j : Idx)
    (h1 : Bundles.Moves i j A C) (h2 : Bundles.Moves i j B D)
    (h3 : Bundles.Moves j i A U) (h4 : Bundles.Moves j i B V)
    (hl : EarnsAny (Bundles.ind ∘ C) (Bundles.ind ∘ D))
    (hr : EarnsAny (Bundles.ind ∘ U) (Bundles.ind ∘ V)) :
    EarnsAny (Bundles.ind ∘ A) (Bundles.ind ∘ B) := by
  intro p
  rcases le_total (p j : ℝ) (p i : ℝ) with hji | hij
  · obtain ⟨q, t, hc, hd⟩ := hl p
    exact ⟨q, t, (Bundles.moves_le hji h1).trans hc, (Bundles.moves_le hji h2).trans hd⟩
  · obtain ⟨q, t, hu, hv⟩ := hr p
    exact ⟨q, t, (Bundles.moves_le hij h3).trans hu, (Bundles.moves_le hij h4).trans hv⟩

theorem sparse9_sound {H T : ℕ} {P : Proof} (hsparse : sparse9 P = true)
    (hc : verify P H T = true) (hf : Monotone (read H)) :
    Earns9 (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  induction P generalizing H T with
  | wire a b c d e =>
    rw [verify] at hc; rw [sparse9, decide_eq_true_eq] at hsparse
    exact sparse9_leaf hc hsparse hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify, Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hne, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    simp only [sparse9, Bool.and_eq_true] at hsparse
    obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := hsparse
    refine earns9_step i j hne (Bundles.Masks.ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs s1 h1 (by rw [Bundles.Masks.read_same]; exact hf.comp (Bundles.Ordered.same_mono _ _))
      rwa [Bundles.Masks.read_same, Bundles.Masks.read_same] at hh
    · intro b; cases b
      · have hh := hl s2 h2 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
      · have hh := hr s3 h3 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
    · intro b; cases b
      · have hh := hu s4 h4 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
      · have hh := hv s5 h5 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
  | order i j a b c d l r hl hr =>
    rw [verify, Bool.and_eq_true] at hc; rw [sparse9, Bool.and_eq_true] at hsparse
    exact earns9_order i j (option_moves i j a _) (option_moves i j b _)
      (option_moves j i c _) (option_moves j i d _)
      (hl hsparse.1 hc.1 (option_mono i j a hf)) (hr hsparse.2 hc.2 (option_mono j i c hf))

theorem verify_earnsAny {H T : ℕ} {P : Proof} (hc : verify P H T = true) (hf : Monotone (read H)) :
    EarnsAny (Bundles.ind ∘ read H) (Bundles.ind ∘ read T) := by
  induction P generalizing H T with
  | wire a b c d e =>
    rw [verify] at hc; exact any_leaf hc hf
  | merge i j s l r u v hs hl hr hu hv =>
    simp only [verify, Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨hne, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    refine earnsAny_step i j hne (Bundles.Masks.ind_mono.comp hf) ?_ ?_ ?_
    · have hh := hs h1 (by rw [Bundles.Masks.read_same]; exact hf.comp (Bundles.Ordered.same_mono _ _))
      rwa [Bundles.Masks.read_same, Bundles.Masks.read_same] at hh
    · intro b; cases b
      · have hh := hl h2 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
      · have hh := hr h3 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
    · intro b; cases b
      · have hh := hu h4 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
      · have hh := hv h5 (by rw [Bundles.Masks.read_pin]; exact hf.comp (Bundles.Ordered.pin_mono _ _))
        rwa [Bundles.Masks.read_pin, Bundles.Masks.read_pin] at hh
  | order i j a b c d l r hl hr =>
    rw [verify, Bool.and_eq_true] at hc
    exact earnsAny_order i j (option_moves i j a _) (option_moves i j b _)
      (option_moves j i c _) (option_moves j i d _)
      (hl hc.1 (option_mono i j a hf)) (hr hc.2 (option_mono j i c hf))

/-- Proves `Can ten r.rows` using an arbitrary `MaskValue.Proof` (including `.order`) on `same i j`. -/
def canFlexTest (r : Tuple) (i j : Idx) (P : Proof) : Bool :=
  (i != j) && upward (same i j (assemble ten r.rows true)) &&
    verify P (same i j (assemble ten r.rows true)) (same i j (assemble ten r.rows false))

private lemma ten_live_all (i : Idx) : ten.live i = true := by
  fin_cases i <;> decide

theorem can_of_flex {r : Tuple} {i j : Idx} {P : Proof} (h : canFlexTest r i j P = true) :
    Can ten r.rows := by
  simp only [canFlexTest, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hne, hup⟩, hver⟩ := h
  have hea := verify_earnsAny hver (mono_of_upward hup)
  refine ⟨i, j, ten_live_all i, ten_live_all j, hne, fun p => ?_⟩
  obtain ⟨q, u, hH, hT⟩ := hea p
  refine ⟨q, u, fun b => ?_⟩
  cases b
  · exact hT
  · exact hH

/-- Executable checker for a `bound = 9` order inequality `q u ≤ q l`. -/
structure Ord9Step where
  u  : Idx
  l  : Idx
  fH : Bool
  fT : Bool
  P  : Proof

def checkOrd9 (U : Tuple) (s : Ord9Step) : Bool :=
  let H := assemble ten U.rows true
  let T := assemble ten U.rows false
  upward H && sparse9 s.P && verify s.P (option s.u s.l s.fH H) (option s.u s.l s.fT T)

theorem order9_sound {p : Bias} {t : Tab} {w : ℝ} {U : Tuple}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h11 : (live p).card = 11)
    {q : Bundles.Bias Idx} {a : I}
    (hpay : value 7 ≤ min ((a : ℝ) * Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows true)))
      ((1 - (a : ℝ)) * Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows false))))
    {s : Ord9Step} (hok : checkOrd9 U s = true) :
    (q s.u : ℝ) ≤ q s.l := by
  by_contra! hlt
  have hle : (q s.l : ℝ) ≤ q s.u := hlt.le
  simp only [checkOrd9, Bool.and_eq_true] at hok
  obtain ⟨⟨hup, hsp⟩, hver⟩ := hok
  have hf := option_mono s.u s.l s.fH (mono_of_upward hup)
  obtain ⟨q5, u5, hq9, hH5, hT5⟩ := sparse9_sound hsp hver hf q
  have hH : Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows true)) ≤
      SignedPair.col q5 u5 Finset.univ true :=
    (Bundles.moves_le hle (option_moves s.u s.l s.fH _)).trans hH5
  have hT : Bundles.avg q (Bundles.ind ∘ read (assemble ten U.rows false)) ≤
      SignedPair.col q5 u5 Finset.univ false :=
    (Bundles.moves_le hle (option_moves s.u s.l s.fT _)).trans hT5
  have hpay5 : value 7 ≤ min ((a : ℝ) * SignedPair.col q5 u5 Finset.univ true)
      ((1 - (a : ℝ)) * SignedPair.col q5 u5 Finset.univ false) :=
    hpay.trans (min_le_min (mul_le_mul_of_nonneg_left hH a.property.1)
      (mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr a.property.2)))
  exact sparse9_contradiction ht hn h11 hq9 a hpay5

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenSparse9
