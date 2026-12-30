import ElevenFreeBook
import ElevenSWAR00
import ElevenSWAR01
import ElevenSWAR02
import ElevenSWAR03
import ElevenSWAR04
import ElevenSWAR05
import ElevenSWAR06
import ElevenSWAR07
import ElevenSWAR08
import ElevenSWAR09
import ElevenSWAR10
import ElevenSWAR11

/-! # Generic Bridge from `Frame11 p g` + `Least p t (value 7) w` to Graph Certificate Refutation

Connects any surviving 11-edge no-leaf graph `Frame11 p g` (`g : Fin 22`) to:
1. Its exact 11-edge forced/free code `actualCode < 3^11`, proving `validCode g actualCode = true`
   via `Wire.remaining_tip`, `SquareCount.thin`, `FreeOptions.selected`/`single`, and
   `FreeLocal.plain_of_no_incidence`.
2. Canonical reindexing under `Aut(G_g) × Z₂` (`reindexFrame` + `flip : Bool`), constructing
   `ElevenSpec p t w g code' m' flip` with `∀ v, m' v ∈ bookAt (mkCodeCtx g code') v`.
3. Dispatch of all `67,481` combinatorial tables via `ElevenFreeBook.checkEntry_sound` and all
   `12` analytic exceptions (`0..11`) via `ElevenSWAR00..11.analytic_false` (including the
   proved `|Aut| = 8` symmetry reduction for `ElevenSWAR05` on `G10 code = 4`). -/

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenFreeBridge
open BinaryReduction BinaryReduction.Rigidity Wire Channel
open Bundles.Masks (Idx X read)
open ElevenGraph (canonMask pairIdx Frame11)
open ElevenSWAR (pow3 TipCond)
open ElevenMask
open ElevenFreeBook

set_option exponentiation.threshold 1100

/-! ## 1. Auxiliary Bitwise & Key Helpers -/

private lemma key_succ_bridge (n : ℕ) (z : Fin (n + 1) → Bool) :
    Bundles.Profile.key z =
      Bundles.Profile.key (fun r : Fin n => z r.castSucc) +
      if z (Fin.last n) then 2 ^ n else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hkn : k < n
  · rw [Bundles.Profile.key_bit z ⟨k, by omega⟩]
    cases hz : z (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact (Bundles.Profile.key_bit (fun r : Fin n => z r.castSucc) ⟨k, hkn⟩).symm
    · simp only [↓reduceIte]
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hev : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨c, hc⟩ := hev
      have hrhs : (Bundles.Profile.key (fun r : Fin n => z r.castSucc) + 2 ^ n).testBit k =
          (Bundles.Profile.key (fun r : Fin n => z r.castSucc)).testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_comm, hpow, Nat.mul_add_div (by positivity), hc, Nat.mul_add_mod]
      rw [hrhs, Bundles.Profile.key_bit (fun r : Fin n => z r.castSucc) ⟨k, hkn⟩]
      rfl
  · by_cases hkeq : k = n
    · subst hkeq
      rw [Bundles.Profile.key_bit z ⟨k, Nat.lt_succ_self k⟩]
      have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast]
      have hlt := Bundles.Profile.key_lt (fun r : Fin k => z r.castSucc)
      cases hz : z (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact (Nat.testBit_lt_two_pow hlt).symm
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
          Nat.div_eq_of_lt hlt]
        rfl
    · have hkgt : n + 1 ≤ k := by omega
      have h1 : Bundles.Profile.key z < 2 ^ k :=
        lt_of_lt_of_le (Bundles.Profile.key_lt z) (Nat.pow_le_pow_right (by omega) hkgt)
      have h2 : Bundles.Profile.key (fun r : Fin n => z r.castSucc) +
          (if z (Fin.last n) then 2 ^ n else 0) < 2 ^ k := by
        have hlt := Bundles.Profile.key_lt (fun r : Fin n => z r.castSucc)
        have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkgt
        rw [Nat.pow_succ, Nat.mul_two] at hle
        split_ifs <;> omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma key_not_add : ∀ (n : ℕ) (z : Fin n → Bool),
    Bundles.Profile.key z + Bundles.Profile.key (fun r => !(z r)) = 2 ^ n - 1
  | 0, z => by
    have h1 := Bundles.Profile.key_lt z
    have h2 := Bundles.Profile.key_lt (fun r => !(z r))
    simp at h1 h2; omega
  | n + 1, z => by
    rw [key_succ_bridge n z, key_succ_bridge n (fun r => !(z r))]
    have ih := key_not_add n (fun r => z r.castSucc)
    have hpow : 0 < 2 ^ n := by positivity
    rw [Nat.pow_succ, Nat.mul_two]
    cases hz : z (Fin.last n) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma key_not_eq (n : ℕ) (z : Fin n → Bool) :
    (1 <<< n) - 1 - Bundles.Profile.key (fun r => !(z r)) = Bundles.Profile.key z := by
  have h := key_not_add n z
  rw [Nat.shiftLeft_eq, one_mul]; omega

/-! ## 2. `Frame11` Incidence, `Aut(G_g)` Reindexing, and `validCode_actual` -/

noncomputable section

private lemma spoke_val {i j : Player} (h : i ≠ j) : (spoke i j).val = {i, j} := by
  simp [spoke, h]

private lemma min_deg_ge_2 : ∀ (g : Fin 22) (v : Fin 7), 2 ≤ (incEdges g v).length := by decide

private lemma ports_eq_incEdges {p : Bias} {g : Fin 22} (F : Frame11 p g) (v : Fin 7) (d : Axis) :
    d ∈ ports p (F.v v) ↔ ∃ e ∈ incEdges g v, edgeAxis F e = d := by
  constructor
  · intro hd
    obtain ⟨hdlive, hvm⟩ := Finset.mem_filter.mp hd
    obtain ⟨x, y, hxy, hval⟩ := Finset.card_eq_two.mp d.property
    have hmem : F.v v = x ∨ F.v v = y := by
      rw [hval, Finset.mem_insert, Finset.mem_singleton] at hvm; exact hvm
    have hq : ∃ q : Player, q ≠ F.v v ∧ d = spoke (F.v v) q := by
      rcases hmem with hx | hy
      · refine ⟨y, (hx ▸ hxy).symm, Subtype.ext ?_⟩
        rw [hval, ← hx, spoke_val (hx ▸ hxy)]
      · refine ⟨x, hy ▸ hxy, Subtype.ext ?_⟩
        rw [hval, ← hy, spoke_val (hy ▸ hxy.symm), Finset.pair_comm]
    obtain ⟨q, hqne, hdeq⟩ := hq
    obtain ⟨w, hw⟩ := F.bij.2 q
    have hwv : w ≠ v := fun h => hqne (by rw [← hw, h])
    have hlink_vw : Link p (F.v v) (F.v w) := ⟨F.bij.1.ne hwv.symm, by
      rw [hw]; exact hdeq ▸ hdlive⟩
    rcases lt_or_gt_of_ne hwv with hlt | hlt
    · have hbit := (F.link w v hlt).mp hlink_vw.flip
      obtain ⟨e, he⟩ := edgeEnds_surj g hlt hbit
      refine ⟨e, ?_, ?_⟩
      · simp [incEdges, List.mem_filter, List.mem_finRange, he]
      · rw [edgeAxis, he]; dsimp only; rw [spoke_symm (F.bij.1.ne hlt.ne.symm), hw, hdeq]
    · have hbit := (F.link v w hlt).mp hlink_vw
      obtain ⟨e, he⟩ := edgeEnds_surj g hlt hbit
      refine ⟨e, ?_, ?_⟩
      · simp [incEdges, List.mem_filter, List.mem_finRange, he]
      · rw [edgeAxis, he]; dsimp only; rw [hw, hdeq]
  · rintro ⟨e, he, rfl⟩
    simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      beq_iff_eq] at he
    refine Finset.mem_filter.mpr ⟨edgeAxis_live F e, ?_⟩
    have hne : F.v (edgeEnds g e).1 ≠ F.v (edgeEnds g e).2 := F.bij.1.ne (edgeEnds_lt g e).ne
    rw [edgeAxis, spoke_val hne, Finset.mem_insert, Finset.mem_singleton]
    rcases he with h1 | h2
    · exact .inl (congrArg F.v h1.symm)
    · exact .inr (congrArg F.v h2.symm)

private lemma not_both_forces_11 {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22}
    (ht : Least p t (value 7) w) (F : Frame11 p g) (e : Fin 11) :
    ¬(Forces t p (edgeAxis F e) true ∧ Forces t p (edgeAxis F e) false) := by
  rintro ⟨hT, hF⟩
  have hdec : Decodes t p (edgeAxis F e) := fun b => by cases b; exact hF; exact hT
  have hiso := hdec.isolated ht
  set v := (edgeEnds g e).1
  have he_mem : e ∈ incEdges g v := by
    simp [incEdges, List.mem_filter, List.mem_finRange, v]
  have hlen := min_deg_ge_2 g v
  have hnd : (incEdges g v).Nodup := (List.nodup_finRange 11).filter _
  obtain ⟨e', he'_mem, he'_ne⟩ : ∃ e' ∈ incEdges g v, e' ≠ e := by
    by_contra! hall
    have hsub : incEdges g v ⊆ [e] := fun x hx => List.mem_singleton.mpr (hall x hx)
    have hle := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
    simp at hle; omega
  have hd1 := (ports_eq_incEdges F v (edgeAxis F e)).mpr ⟨e, he_mem, rfl⟩
  have hd2 := (ports_eq_incEdges F v (edgeAxis F e')).mpr ⟨e', he'_mem, rfl⟩
  exact Finset.disjoint_left.mp
    (hiso.2 (edgeAxis F e') (Finset.mem_filter.mp hd2).1 ((edgeAxis_inj F).ne he'_ne.symm))
    (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2

private lemma isAut_bijective {g : Fin 22} {σ : Fin 7 → Fin 7} (hσ : isAut g σ = true) :
    Function.Bijective σ := by
  simp only [isAut, Bool.and_eq_true] at hσ
  have hsurj : Function.Surjective σ := fun y => by
    have h1 := List.all_eq_true.mp hσ.1 y (List.mem_finRange y)
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h1
    exact ⟨x, beq_iff_eq.mp hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma isAut_bit {g : Fin 22} {σ : Fin 7 → Fin 7} (hσ : isAut g σ = true)
    {a b : Fin 7} (hab : a < b) :
    (canonMask g).testBit (pairIdx (if (σ a).val < (σ b).val then σ a else σ b).val
      (if (σ a).val < (σ b).val then σ b else σ a).val) =
    (canonMask g).testBit (pairIdx a.val b.val) := by
  simp only [isAut, Bool.and_eq_true] at hσ
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hσ.2 a (List.mem_finRange a)) b (List.mem_finRange b)
  have hlt : a.val < b.val := hab
  rw [if_pos hlt] at h1
  exact beq_iff_eq.mp h1

def reindexFrame {p : Bias} {g : Fin 22} (F : Frame11 p g) (σ : Fin 7 → Fin 7)
    (hσ : isAut g σ = true) : Frame11 p g where
  v := F.v ∘ σ
  bij := F.bij.comp (isAut_bijective hσ)
  link := fun a b hab => by
    have hne : σ a ≠ σ b := (isAut_bijective hσ).1.ne hab.ne
    have hbit := isAut_bit hσ hab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hltv : (σ a).val < (σ b).val := hlt
      simp only [if_pos hltv] at hbit
      rw [← hbit]; exact F.link (σ a) (σ b) hlt
    · have hltv : ¬((σ a).val < (σ b).val) := by intro h; exact lt_asymm h hlt
      simp only [if_neg hltv] at hbit
      rw [← hbit]
      exact ⟨fun hl => (F.link (σ b) (σ a) hlt).mp hl.flip,
             fun hb => ((F.link (σ b) (σ a) hlt).mpr hb).flip⟩

private lemma edgeEnds_autEdge {g : Fin 22} {σ : Fin 7 → Fin 7} (hσ : isAut g σ = true)
    (e : Fin 11) :
    let (a, b) := edgeEnds g e
    edgeEnds g (autEdge g σ e) =
      if (σ a).val < (σ b).val then (σ a, σ b) else (σ b, σ a) := by
  set a := (edgeEnds g e).1
  set b := (edgeEnds g e).2
  have hab : a < b := edgeEnds_lt g e
  have hne : σ a ≠ σ b := (isAut_bijective hσ).1.ne hab.ne
  have hbit := isAut_bit hσ hab
  rw [edgeEnds_bit g e] at hbit
  set u := if (σ a).val < (σ b).val then σ a else σ b
  set v := if (σ a).val < (σ b).val then σ b else σ a
  have huv : u < v := by
    dsimp only [u, v]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (Nat.le_of_not_lt h) hne.symm
  obtain ⟨e', he'⟩ := edgeEnds_surj g huv hbit
  have hfind : findEdge g (σ a) (σ b) = some e' := by
    unfold findEdge
    cases hf : (List.finRange 11).find? (fun x => edgeEnds g x == (u, v)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf e' (List.mem_finRange e')
      simp [he'] at hnone
    | some e'' =>
      have hsome : (edgeEnds g e'' == (u, v)) = true :=
        @List.find?_some _ (fun x => edgeEnds g x == (u, v)) _ _ hf
      have he'' := beq_iff_eq.mp hsome
      have heq : e'' = e' := edgeEnds_inj g (he''.trans he'.symm)
      rw [heq]
  show edgeEnds g ((findEdge g (σ a) (σ b)).getD 0) =
    (if (σ a).val < (σ b).val then (σ a, σ b) else (σ b, σ a))
  rw [hfind, Option.getD_some, he']
  dsimp only [u, v]; split_ifs <;> rfl

lemma edgeAxis_reindex {p : Bias} {g : Fin 22} (F : Frame11 p g) (σ : Fin 7 → Fin 7)
    (hσ : isAut g σ = true) (e : Fin 11) :
    edgeAxis (reindexFrame F σ hσ) e = edgeAxis F (autEdge g σ e) := by
  have he := edgeEnds_autEdge hσ e
  set a := (edgeEnds g e).1
  set b := (edgeEnds g e).2
  have hne : F.v (σ a) ≠ F.v (σ b) := (F.bij.comp (isAut_bijective hσ)).1.ne (edgeEnds_lt g e).ne
  unfold edgeAxis reindexFrame
  dsimp only [Function.comp_apply]
  rw [he]
  split_ifs
  · rfl
  · exact spoke_symm hne.symm

open Classical in
def actualLab (p : Bias) (t : Tab) {g : Fin 22} (F : Frame11 p g) (e : Fin 11) : ℕ :=
  if Forces t p (edgeAxis F e) true then 1
  else if Forces t p (edgeAxis F e) false then 2
  else 0

private lemma actualLab_lt (p : Bias) (t : Tab) {g : Fin 22} (F : Frame11 p g) (e : Fin 11) :
    actualLab p t F e < 3 := by
  unfold actualLab; split_ifs <;> omega

private lemma actualLab_iff {p : Bias} {t : Tab} {w : ℝ} {g : Fin 22}
    (ht : Least p t (value 7) w) (F : Frame11 p g) (e : Fin 11) :
    (actualLab p t F e = 1 ↔ Forces t p (edgeAxis F e) true) ∧
    (actualLab p t F e = 2 ↔ Forces t p (edgeAxis F e) false) ∧
    (actualLab p t F e = 0 ↔ Free p t (edgeAxis F e)) := by
  have hnb := not_both_forces_11 ht F e
  unfold actualLab
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h1 h2 <;> simp [h1]
  · split_ifs with h1 h2
    · exact ⟨by omega, fun hf => (hnb ⟨h1, hf⟩).elim⟩
    · simp [h2]
    · simp [h2]
  · split_ifs with h1 h2
    · exact ⟨fun h => (by cases h), fun hfr => (hfr.2 true h1).elim⟩
    · exact ⟨fun h => (by cases h), fun hfr => (hfr.2 false h2).elim⟩
    · exact ⟨fun _ => ⟨edgeAxis_live F e, fun b => by cases b; exact h2; exact h1⟩, fun _ => rfl⟩

def actualCode (p : Bias) (t : Tab) {g : Fin 22} (F : Frame11 p g) : ℕ :=
  let l := actualLab p t F
  l 0 + 3 * (l 1 + 3 * (l 2 + 3 * (l 3 + 3 * (l 4 + 3 * (l 5 +
    3 * (l 6 + 3 * (l 7 + 3 * (l 8 + 3 * (l 9 + 3 * l 10)))))))))

private lemma base3_lt (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ)
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (h3 : a3 < 3) (h4 : a4 < 3)
    (h5 : a5 < 3) (h6 : a6 < 3) (h7 : a7 < 3) (h8 : a8 < 3) (h9 : a9 < 3) (h10 : a10 < 3) :
    a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * (a4 + 3 * (a5 +
      3 * (a6 + 3 * (a7 + 3 * (a8 + 3 * (a9 + 3 * a10))))))))) < 177147 := by
  have c0 : a0 ≤ 2 := by omega
  have c1 : a1 ≤ 2 := by omega
  have c2 : a2 ≤ 2 := by omega
  have c3 : a3 ≤ 2 := by omega
  have c4 : a4 ≤ 2 := by omega
  have c5 : a5 ≤ 2 := by omega
  have c6 : a6 ≤ 2 := by omega
  have c7 : a7 ≤ 2 := by omega
  have c8 : a8 ≤ 2 := by omega
  have c9 : a9 ≤ 2 := by omega
  have c10 : a10 ≤ 2 := by omega
  linarith

private lemma actualCode_lt (p : Bias) (t : Tab) {g : Fin 22} (F : Frame11 p g) :
    actualCode p t F < pow3 11 := by
  have hp11 : pow3 11 = 177147 := rfl
  rw [hp11]
  exact base3_lt _ _ _ _ _ _ _ _ _ _ _
    (actualLab_lt p t F 0) (actualLab_lt p t F 1) (actualLab_lt p t F 2) (actualLab_lt p t F 3)
    (actualLab_lt p t F 4) (actualLab_lt p t F 5) (actualLab_lt p t F 6) (actualLab_lt p t F 7)
    (actualLab_lt p t F 8) (actualLab_lt p t F 9) (actualLab_lt p t F 10)

private lemma edgeLab_actualCode (p : Bias) (t : Tab) {g : Fin 22} (F : Frame11 p g) (e : Fin 11) :
    edgeLab (actualCode p t F) e = actualLab p t F e := by
  let l := actualLab p t F
  have h := base3_digit (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 8) (l 9) (l 10)
    (actualLab_lt p t F 0) (actualLab_lt p t F 1) (actualLab_lt p t F 2) (actualLab_lt p t F 3)
    (actualLab_lt p t F 4) (actualLab_lt p t F 5) (actualLab_lt p t F 6) (actualLab_lt p t F 7)
    (actualLab_lt p t F 8) (actualLab_lt p t F 9) (actualLab_lt p t F 10) e
  have hv : ![l 0, l 1, l 2, l 3, l 4, l 5, l 6, l 7, l 8, l 9, l 10] e = l e := by
    fin_cases e <;> rfl
  rw [hv] at h; exact h

/-- Build the `Triangle` and `Tip` proof for any entry of `tipInfo g`. -/
private lemma tip_triangle {p : Bias} {g : Fin 22} (F : Frame11 p g)
    {v u0 u1 : Fin 7} {e0 e1 eb : Fin 11}
    (htip : (v, u0, u1, e0, e1, eb) ∈ tipInfo g) :
    ∃ r : Triangle,
      r.k = F.v v ∧ r.i = F.v u0 ∧ r.j = F.v u1 ∧
      r.d = edgeAxis F e0 ∧ r.f = edgeAxis F e1 ∧ r.e = edgeAxis F eb ∧
      Tip p r.k r.i r.j := by
  have hs := tipInfo_sound g (v, u0, u1, e0, e1, eb) htip
  dsimp only at hs
  obtain ⟨hvu0, hvu1, hu01, he0_ends, he1_ends, heb_ends, hinc⟩ := hs
  have hij : F.v u0 ≠ F.v u1 := F.bij.1.ne hu01.ne
  have hjk : F.v u1 ≠ F.v v := F.bij.1.ne hvu1.symm
  have hki : F.v v ≠ F.v u0 := F.bij.1.ne hvu0
  let r : Triangle := ⟨F.v u0, F.v u1, F.v v, hij, hjk, hki⟩
  have he0_eq : r.d = edgeAxis F e0 := by
    unfold edgeAxis Triangle.d r
    rcases he0_ends with h | h <;> rw [h]
    exact spoke_symm hki.symm
  have he1_eq : r.f = edgeAxis F e1 := by
    unfold edgeAxis Triangle.f r
    rcases he1_ends with h | h <;> rw [h]
    · exact spoke_symm hjk.symm
  have heb_eq : r.e = edgeAxis F eb := by
    unfold edgeAxis Triangle.e r; rw [heb_ends]
  have hTip : Tip p r.k r.i r.j := by
    intro q hlink
    have hd_port : spoke (F.v v) q ∈ ports p (F.v v) := by
      refine Finset.mem_filter.mpr ⟨hlink.2, ?_⟩
      rw [spoke_val hlink.1]; exact Finset.mem_insert_self _ _
    obtain ⟨e, he_inc, he_ax⟩ := (ports_eq_incEdges F v _).mp hd_port
    have he_mem : e = e0 ∨ e = e1 := by
      rcases hinc with h | h <;> rw [h] at he_inc <;> simp at he_inc <;> tauto
    have hpair : ({F.v v, q} : Finset Player) = (edgeAxis F e).val := by
      rw [he_ax, spoke_val hlink.1]
    rcases he_mem with he0' | he1'
    · rw [he0'] at hpair
      have hv0 : (edgeAxis F e0).val = {F.v v, F.v u0} := by
        rcases he0_ends with h | h
        · rw [edgeAxis, h]; exact spoke_val hki
        · rw [edgeAxis, h]; dsimp only; rw [spoke_val hki.symm, Finset.pair_comm]
      rw [hv0] at hpair
      have hqmem : q ∈ ({F.v v, F.v u0} : Finset Player) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
      exact .inl (hqmem.resolve_left hlink.1.symm)
    · rw [he1'] at hpair
      have hv1 : (edgeAxis F e1).val = {F.v u1, F.v v} := by
        rcases he1_ends with h | h
        · rw [edgeAxis, h]; dsimp only; rw [spoke_val hjk.symm, Finset.pair_comm]
        · rw [edgeAxis, h]; exact spoke_val hjk
      rw [hv1] at hpair
      have hqmem : q ∈ ({F.v u1, F.v v} : Finset Player) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
      exact .inr (hqmem.resolve_right hlink.1.symm)
  exact ⟨r, rfl, rfl, rfl, he0_eq, he1_eq, heb_eq, hTip⟩

private lemma validCode_actual {p : Bias} {t : Tab} {w j : ℝ} {g : Fin 22}
    (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j) < value 7)
    (F : Frame11 p g) :
    validCode g (actualCode p t F) = true := by
  set code := actualCode p t F
  have hlab (e : Fin 11) : edgeLab code e = actualLab p t F e := edgeLab_actualCode p t F e
  have hiff (e : Fin 11) := actualLab_iff ht F e
  -- 1. tipOK
  have htipOK : tipOK g code = true := by
    unfold tipOK
    refine List.all_eq_true.mpr fun tp htp => ?_
    rcases tp with ⟨v, u0, u1, e0, e1, eb⟩
    obtain ⟨r, _, _, _, he0, he1, heb, hTip⟩ := tip_triangle F htp
    have hct := Wire.remaining_tip ht hj he hv r hTip
      (he0.symm ▸ edgeAxis_live F e0) (he1.symm ▸ edgeAxis_live F e1)
    obtain ⟨hfree_eb, col, hf0, hf1⟩ := hct
    rw [he0] at hf0; rw [he1] at hf1; rw [heb] at hfree_eb
    have hlb : edgeLab code eb = 0 := (hlab eb).trans ((hiff eb).2.2.mpr hfree_eb)
    cases col
    · have hl0 : edgeLab code e0 = 2 := (hlab e0).trans ((hiff e0).2.1.mpr hf0)
      have hl1 : edgeLab code e1 = 2 := (hlab e1).trans ((hiff e1).2.1.mpr hf1)
      simp [hl0, hl1, hlb]
    · have hl0 : edgeLab code e0 = 1 := (hlab e0).trans ((hiff e0).1.mpr hf0)
      have hl1 : edgeLab code e1 = 1 := (hlab e1).trans ((hiff e1).1.mpr hf1)
      simp [hl0, hl1, hlb]
  -- 2. squareOK
  have hsqOK : squareOK g code = true := by
    unfold squareOK
    refine List.all_eq_true.mpr fun sq hsq => ?_
    rcases sq with ⟨a, b, c, d, eac, ead, ebc, ebd⟩
    have hs := squareInfo_sound g (a, b, c, d, eac, ead, ebc, ebd) hsq
    dsimp only at hs
    obtain ⟨hab, hcd, hac, had, hbc, hbd, heac, head, hebc, hebd⟩ := hs
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
    by_contra! hbad
    obtain ⟨⟨⟨hl0ne, hl1⟩, hl2⟩, hl3⟩ := hbad
    have hcol : ∃ col : Bool,
        Forces t p (edgeAxis F eac) col ∧ Forces t p (edgeAxis F ead) col ∧
        Forces t p (edgeAxis F ebc) col ∧ Forces t p (edgeAxis F ebd) col := by
      have hlt : edgeLab code eac < 3 := by rw [hlab]; exact actualLab_lt p t F eac
      interval_cases h0 : edgeLab code eac
      · exact (hl0ne rfl).elim
      · exact ⟨true, (hiff eac).1.mp ((hlab eac).symm.trans h0),
          (hiff ead).1.mp ((hlab ead).symm.trans hl1.symm),
          (hiff ebc).1.mp ((hlab ebc).symm.trans hl2.symm),
          (hiff ebd).1.mp ((hlab ebd).symm.trans hl3.symm)⟩
      · exact ⟨false, (hiff eac).2.1.mp ((hlab eac).symm.trans h0),
          (hiff ead).2.1.mp ((hlab ead).symm.trans hl1.symm),
          (hiff ebc).2.1.mp ((hlab ebc).symm.trans hl2.symm),
          (hiff ebd).2.1.mp ((hlab ebd).symm.trans hl3.symm)⟩
    obtain ⟨col, hfac, hfad, hfbc, hfbd⟩ := hcol
    have mk_fan (u x : Fin 7) (hux : u ≠ x) (e : Fin 11)
        (hend : edgeEnds g e = (u, x) ∨ edgeEnds g e = (x, u))
        (hf : Forces t p (edgeAxis F e) col) :
        F.v x ∈ fan (prior (SquareCount.forced p t col)) (F.v u) := by
      rw [mem_fan, Link, prior_live]
      have hsp : spoke (F.v u) (F.v x) = edgeAxis F e := by
        unfold edgeAxis
        rcases hend with h | h <;> rw [h]
        exact spoke_symm (F.bij.1.ne hux.symm)
      exact ⟨F.bij.1.ne hux, SquareCount.mem_forced.mpr ⟨hsp ▸ edgeAxis_live F e, hsp ▸ hf⟩⟩
    have hc_mem : F.v c ∈ fan (prior (SquareCount.forced p t col)) (F.v a) ∩
        fan (prior (SquareCount.forced p t col)) (F.v b) :=
      Finset.mem_inter.mpr ⟨mk_fan a c hac eac heac hfac, mk_fan b c hbc ebc hebc hfbc⟩
    have hd_mem : F.v d ∈ fan (prior (SquareCount.forced p t col)) (F.v a) ∩
        fan (prior (SquareCount.forced p t col)) (F.v b) :=
      Finset.mem_inter.mpr ⟨mk_fan a d had ead head hfad, mk_fan b d hbd ebd hebd hfbd⟩
    have hthin := SquareCount.thin ht col (F.v a) (F.v b) (F.bij.1.ne hab.ne)
    exact F.bij.1.ne hcd.ne (Finset.card_le_one.mp hthin _ hc_mem _ hd_mem)
  -- 3. degBookOK
  have hdegOK : degBookOK g code = true := by
    unfold degBookOK
    refine List.all_eq_true.mpr fun v _ => ?_
    set ctx := mkCodeCtx g code
    have hnf_le : (ctx.freeE v).length ≤ 4 := tipOK_freeE_le_4 g code htipOK v
    have ha_iff : ((!(ctx.f1E v).isEmpty) = true) ↔ FixedColour p t (F.v v) true := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, ctx, mkCodeCtx,
        List.mem_filter, beq_iff_eq, FixedColour]
      constructor
      · rintro ⟨e, he_inc, he_l⟩
        exact ⟨edgeAxis F e, (ports_eq_incEdges F v _).mpr ⟨e, he_inc, rfl⟩,
          (hiff e).1.mp ((hlab e).symm.trans he_l)⟩
      · rintro ⟨d, hd, hfd⟩
        obtain ⟨e, he_inc, rfl⟩ := (ports_eq_incEdges F v d).mp hd
        exact ⟨e, he_inc, (hlab e).trans ((hiff e).1.mpr hfd)⟩
    have hb_iff : ((!(ctx.f2E v).isEmpty) = true) ↔ FixedColour p t (F.v v) false := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, ctx, mkCodeCtx,
        List.mem_filter, beq_iff_eq, FixedColour]
      constructor
      · rintro ⟨e, he_inc, he_l⟩
        exact ⟨edgeAxis F e, (ports_eq_incEdges F v _).mpr ⟨e, he_inc, rfl⟩,
          (hiff e).2.1.mp ((hlab e).symm.trans he_l)⟩
      · rintro ⟨d, hd, hfd⟩
        obtain ⟨e, he_inc, rfl⟩ := (ports_eq_incEdges F v d).mp hd
        exact ⟨e, he_inc, (hlab e).trans ((hiff e).2.1.mpr hfd)⟩
    have hL_nodup : (ctx.freeE v).Nodup := ((List.nodup_finRange 11).filter _).filter _
    let L : FreeList p t (F.v v) (ctx.freeE v).length :=
      { v := fun r => edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)
        inj := fun r1 r2 heq => by
          have he := edgeAxis_inj F heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp he)
        mem := fun r => by
          have hm : (ctx.freeE v)[r.val]'r.isLt ∈ ctx.freeE v := List.getElem_mem _
          simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq] at hm
          exact ⟨(ports_eq_incEdges F v _).mpr ⟨_, hm.1, rfl⟩,
            (hiff _).2.2.mp ((hlab _).symm.trans hm.2)⟩
        complete := fun d hd hfd => by
          obtain ⟨e, he_inc, rfl⟩ := (ports_eq_incEdges F v d).mp hd
          have hm : e ∈ ctx.freeE v := by
            simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]
            exact ⟨he_inc, (hlab e).trans ((hiff e).2.2.mpr hfd)⟩
          obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp hm
          exact ⟨⟨r, hr⟩, congrArg (edgeAxis F) hre⟩ }
    dsimp only
    match hnf : (ctx.freeE v).length with
    | 0 =>
      have hnofree : ∀ d ∈ ports p (F.v v), ¬Free p t d := fun d hd hfd => by
        obtain ⟨r, _⟩ := L.complete d hd hfd
        have := r.isLt; omega
      have hdeg := min_deg_ge_2 g v
      obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ incEdges g v := by
        cases hinc : incEdges g v with
        | nil => rw [hinc] at hdeg; simp at hdeg
        | cons x _ => exact ⟨x, List.mem_cons_self⟩
      have hd0 : edgeAxis F e0 ∈ ports p (F.v v) := (ports_eq_incEdges F v _).mpr ⟨e0, he0, rfl⟩
      rcases plain_of_no_incidence ht hnofree with hPT | hPF
      · have ha : (!(ctx.f1E v).isEmpty) = true := ha_iff.mpr ⟨edgeAxis F e0, hd0, hPT _ hd0⟩
        have hb : (!(ctx.f2E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨d, hd, hfd⟩ := hb_iff.mp h
          obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
          exact not_both_forces_11 ht F e ⟨hPT _ hd, hfd⟩
        simp [ha, hb]
      · have hb : (!(ctx.f2E v).isEmpty) = true := hb_iff.mpr ⟨edgeAxis F e0, hd0, hPF _ hd0⟩
        have ha : (!(ctx.f1E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
          obtain ⟨d, hd, hfd⟩ := ha_iff.mp h
          obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
          exact not_both_forces_11 ht F e ⟨hfd, hPF _ hd⟩
        simp [ha, hb]
    | 1 =>
      have hmix : Mixed p t (F.v v) := ((hnf ▸ L : FreeList p t (F.v v) 1).single ht).1
      have ha : (!(ctx.f1E v).isEmpty) = true := ha_iff.mpr (hmix true)
      have hb : (!(ctx.f2E v).isEmpty) = true := hb_iff.mpr (hmix false)
      simp [ha, hb]
    | 2 =>
      obtain ⟨m, hm, _⟩ := L.selected ht (.inl hnf)
      have hfpT : forcePresent p t (F.v v) true = !(ctx.f1E v).isEmpty :=
        Bool.eq_iff_iff.mpr (force_iff.trans ha_iff.symm)
      have hfpF : forcePresent p t (F.v v) false = !(ctx.f2E v).isEmpty :=
        Bool.eq_iff_iff.mpr (force_iff.trans hb_iff.symm)
      rw [hnf, hfpT, hfpF] at hm
      cases ha : !(ctx.f1E v).isEmpty <;> cases hb : !(ctx.f2E v).isEmpty
      · rw [ha, hb] at hm
        have hemp : Wire.freeBook 2 false false = [] := by decide
        rw [hemp] at hm; simp at hm
      · rfl
      · rfl
      · rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 => omega
  simp [validCode, htipOK, hsqOK, hdegOK]

/-! ## 3. Constructing `ElevenSpec` on a Reindexed + Color-Flipped Frame -/

private lemma flipLab_iff (flip : Bool) (a : ℕ) (ha : a < 3) :
    (flipLab flip a = 0 ↔ a = 0) ∧
    (flipLab flip a = 1 ↔ a = if flip then 2 else 1) ∧
    (flipLab flip a = 2 ↔ a = if flip then 1 else 2) := by
  cases flip <;> interval_cases a <;> decide

private lemma buildSpec {p : Bias} {t : Tab} {w j : ℝ} {g : Fin 22}
    (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j) < value 7)
    (F : Frame11 p g) (flip : Bool) (code : ℕ)
    (hcode : ∀ e : Fin 11, edgeLab code e = flipLab flip (actualLab p t F e)) :
    ∃ (m : Fin 7 → ℕ) (S : ElevenSpec p t w g code m flip),
      (∀ v : Fin 7, m v ∈ bookAt (mkCodeCtx g code) v) ∧ S.F = F := by
  set ctx := mkCodeCtx g code
  have hiff (e : Fin 11) := actualLab_iff ht F e
  have hlab_free (e : Fin 11) : edgeLab code e = 0 ↔ Free p t (edgeAxis F e) := by
    rw [hcode e, (flipLab_iff flip _ (actualLab_lt p t F e)).1, (hiff e).2.2]
  have hlab_1 (e : Fin 11) : edgeLab code e = 1 ↔ Forces t p (edgeAxis F e) (!flip) := by
    rw [hcode e, (flipLab_iff flip _ (actualLab_lt p t F e)).2.1]
    cases flip
    · exact (hiff e).1
    · exact (hiff e).2.1
  have hlab_2 (e : Fin 11) : edgeLab code e = 2 ↔ Forces t p (edgeAxis F e) flip := by
    rw [hcode e, (flipLab_iff flip _ (actualLab_lt p t F e)).2.2]
    cases flip
    · exact (hiff e).2.1
    · exact (hiff e).1
  have hact_val := validCode_actual ht hj he hv F
  have htip_code : tipOK g code = true := by
    have htip_act : tipOK g (actualCode p t F) = true := by
      simp only [validCode, Bool.and_eq_true] at hact_val; exact hact_val.1.1
    unfold tipOK at htip_act ⊢
    refine List.all_eq_true.mpr fun tp htp => ?_
    rcases tp with ⟨tv, tu0, tu1, e0, e1, eb⟩
    have ha := List.all_eq_true.mp htip_act (tv, tu0, tu1, e0, e1, eb) htp
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, edgeLab_actualCode] at ha ⊢
    rw [hcode e0, hcode e1, hcode eb]
    have h0 := (flipLab_iff flip _ (actualLab_lt p t F e0)).1
    have hb := (flipLab_iff flip _ (actualLab_lt p t F eb)).1
    exact ⟨⟨fun h => ha.1.1 (h0.mp h), congrArg (flipLab flip) ha.1.2⟩, hb.mpr ha.2⟩
  have hfree_le (v : Fin 7) : (ctx.freeE v).length ≤ 4 := tipOK_freeE_le_4 g code htip_code v
  -- Per-vertex gate construction
  have hvertex (v : Fin 7) :
      ∃ mv ∈ bookAt ctx v,
        (∀ x : Roll, Wins t p (!flip) x →
          (∃ e ∈ ctx.f2E v, Bool.xor flip (x (edgeAxis F e)) = true) ∨
          mv.testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) = true) ∧
        (∀ x : Roll, Wins t p flip x →
          (∃ e ∈ ctx.f1E v, Bool.xor flip (x (edgeAxis F e)) = false) ∨
          mv.testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) = false) := by
    have ha_iff : ((!(ctx.f1E v).isEmpty) = true) ↔ FixedColour p t (F.v v) (!flip) := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, ctx, mkCodeCtx,
        List.mem_filter, beq_iff_eq, FixedColour]
      constructor
      · rintro ⟨e, hi, hl⟩
        exact ⟨edgeAxis F e, (ports_eq_incEdges F v _).mpr ⟨e, hi, rfl⟩, (hlab_1 e).mp hl⟩
      · rintro ⟨d, hd, hfd⟩
        obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
        exact ⟨e, hi, (hlab_1 e).mpr hfd⟩
    have hb_iff : ((!(ctx.f2E v).isEmpty) = true) ↔ FixedColour p t (F.v v) flip := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, ctx, mkCodeCtx,
        List.mem_filter, beq_iff_eq, FixedColour]
      constructor
      · rintro ⟨e, hi, hl⟩
        exact ⟨edgeAxis F e, (ports_eq_incEdges F v _).mpr ⟨e, hi, rfl⟩, (hlab_2 e).mp hl⟩
      · rintro ⟨d, hd, hfd⟩
        obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
        exact ⟨e, hi, (hlab_2 e).mpr hfd⟩
    have hL_nodup : (ctx.freeE v).Nodup := ((List.nodup_finRange 11).filter _).filter _
    let L : FreeList p t (F.v v) (ctx.freeE v).length :=
      { v := fun r => edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)
        inj := fun r1 r2 heq => Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp (edgeAxis_inj F heq))
        mem := fun r => by
          have hm : (ctx.freeE v)[r.val]'r.isLt ∈ ctx.freeE v := List.getElem_mem _
          simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq] at hm
          exact ⟨(ports_eq_incEdges F v _).mpr ⟨_, hm.1, rfl⟩, (hlab_free _).mp hm.2⟩
        complete := fun d hd hfd => by
          obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
          have hm : e ∈ ctx.freeE v := by
            simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]
            exact ⟨hi, (hlab_free e).mpr hfd⟩
          obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp hm
          exact ⟨⟨r, hr⟩, congrArg (edgeAxis F) hre⟩ }
    have htrig_H (x : Roll) (htr : Trigger p t (F.v v) (!flip) x) :
        ∃ e ∈ ctx.f2E v, Bool.xor flip (x (edgeAxis F e)) = true := by
      obtain ⟨d, hd, hfd, hxd⟩ := htr
      rw [Bool.not_not] at hfd
      obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
      refine ⟨e, ?_, ?_⟩
      · simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_2 e).mpr hfd⟩
      · rw [hxd]; cases flip <;> rfl
    have htrig_T (x : Roll) (htr : Trigger p t (F.v v) flip x) :
        ∃ e ∈ ctx.f1E v, Bool.xor flip (x (edgeAxis F e)) = false := by
      obtain ⟨d, hd, hfd, hxd⟩ := htr
      obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
      refine ⟨e, ?_, ?_⟩
      · simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_1 e).mpr hfd⟩
      · rw [hxd]; cases flip <;> rfl
    have hpass_of_core (mv : ℕ)
        (hcore : ∀ x : Roll, mv.testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
          Bool.xor flip (x (L.v r))) = Bool.xor flip (coreGate p t (F.v v) x)) :
        (∀ x : Roll, Wins t p (!flip) x →
          (∃ e ∈ ctx.f2E v, Bool.xor flip (x (edgeAxis F e)) = true) ∨
          mv.testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) = true) ∧
        (∀ x : Roll, Wins t p flip x →
          (∃ e ∈ ctx.f1E v, Bool.xor flip (x (edgeAxis F e)) = false) ∨
          mv.testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) = false) := by
      constructor
      · intro x hx
        rcases (passes ht hx (F.v v)).2 with htr | hc
        · exact .inl (htrig_H x htr)
        · refine .inr ?_
          change mv.testBit (Bundles.Profile.key fun r => Bool.xor flip (x (L.v r))) = true
          rw [hcore x, hc]; cases flip <;> rfl
      · intro x hx
        rcases (passes ht hx (F.v v)).2 with htr | hc
        · exact .inl (htrig_T x htr)
        · refine .inr ?_
          change mv.testBit (Bundles.Profile.key fun r => Bool.xor flip (x (L.v r))) = false
          rw [hcore x, hc]; cases flip <;> rfl
    have hnf_le_v := hfree_le v
    by_cases hnf0 : (ctx.freeE v).length = 0
    · have hnofree : ∀ d ∈ ports p (F.v v), ¬Free p t d := fun d hd hfd => by
        obtain ⟨r, _⟩ := L.complete d hd hfd
        have := r.isLt; omega
      have hdeg := min_deg_ge_2 g v
      obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ incEdges g v := by
        cases hinc : incEdges g v with
        | nil => rw [hinc] at hdeg; simp at hdeg
        | cons x _ => exact ⟨x, List.mem_cons_self⟩
      have hd0 : edgeAxis F e0 ∈ ports p (F.v v) := (ports_eq_incEdges F v _).mpr ⟨e0, he0, rfl⟩
      have hkey0 (z : Fin (ctx.freeE v).length → Bool) : Bundles.Profile.key z = 0 := by
        have hlt : Bundles.Profile.key z < 1 := (Bundles.Profile.key_lt z).trans_eq (by rw [hnf0]; rfl)
        omega
      rcases plain_of_no_incidence ht hnofree with hPT | hPF
      · cases flip
        · have ha : (!(ctx.f1E v).isEmpty) = true := ha_iff.mpr ⟨edgeAxis F e0, hd0, hPT _ hd0⟩
          have hb : (!(ctx.f2E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨d, hd, hfd⟩ := hb_iff.mp h
            obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact not_both_forces_11 ht F e ⟨hPT _ hd, hfd⟩
          refine ⟨1, by simp [bookAt, hnf0, ha, hb, fastBook], ?_, ?_⟩
          · intro x _; right; rw [hkey0]; rfl
          · intro y hy
            left
            obtain ⟨x, hx⟩ := ht.winning true
            obtain ⟨d, hd, _, hyd⟩ := hit_colour ht (F.v v) hx hy
            obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact ⟨e, by simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_1 e).mpr (hPT _ hd)⟩, by simpa using hyd⟩
        · have hb : (!(ctx.f2E v).isEmpty) = true := hb_iff.mpr ⟨edgeAxis F e0, hd0, hPT _ hd0⟩
          have ha : (!(ctx.f1E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨d, hd, hfd⟩ := ha_iff.mp h
            obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact not_both_forces_11 ht F e ⟨hPT _ hd, hfd⟩
          refine ⟨0, by simp [bookAt, hnf0, ha, hb, fastBook], ?_, ?_⟩
          · intro y hy
            left
            obtain ⟨x, hx⟩ := ht.winning true
            obtain ⟨d, hd, _, hyd⟩ := hit_colour ht (F.v v) hx hy
            obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact ⟨e, by simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_2 e).mpr (hPT _ hd)⟩, by simp [hyd]⟩
          · intro x _; right; rw [hkey0]; rfl
      · cases flip
        · have hb : (!(ctx.f2E v).isEmpty) = true := hb_iff.mpr ⟨edgeAxis F e0, hd0, hPF _ hd0⟩
          have ha : (!(ctx.f1E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨d, hd, hfd⟩ := ha_iff.mp h
            obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact not_both_forces_11 ht F e ⟨hfd, hPF _ hd⟩
          refine ⟨0, by simp [bookAt, hnf0, ha, hb, fastBook], ?_, ?_⟩
          · intro x hx
            left
            obtain ⟨y, hy⟩ := ht.winning false
            obtain ⟨d, hd, hxd, _⟩ := hit_colour ht (F.v v) hx hy
            obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact ⟨e, by simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_2 e).mpr (hPF _ hd)⟩, by simpa using hxd⟩
          · intro y _; right; rw [hkey0]; rfl
        · have ha : (!(ctx.f1E v).isEmpty) = true := ha_iff.mpr ⟨edgeAxis F e0, hd0, hPF _ hd0⟩
          have hb : (!(ctx.f2E v).isEmpty) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨d, hd, hfd⟩ := hb_iff.mp h
            obtain ⟨e, _, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact not_both_forces_11 ht F e ⟨hfd, hPF _ hd⟩
          refine ⟨1, by simp [bookAt, hnf0, ha, hb, fastBook], ?_, ?_⟩
          · intro y _; right; rw [hkey0]; rfl
          · intro x hx
            left
            obtain ⟨y, hy⟩ := ht.winning false
            obtain ⟨d, hd, hxd, _⟩ := hit_colour ht (F.v v) hx hy
            obtain ⟨e, hi, rfl⟩ := (ports_eq_incEdges F v d).mp hd
            exact ⟨e, by simp only [ctx, mkCodeCtx, List.mem_filter, beq_iff_eq]; exact ⟨hi, (hlab_1 e).mpr (hPF _ hd)⟩, by simp [hxd]⟩
    · by_cases hnf1 : (ctx.freeE v).length = 1
      · let L1 : FreeList p t (F.v v) 1 :=
          { v := fun _ => L.v ⟨0, by omega⟩
            inj := fun a b _ => Subsingleton.elim a b
            mem := fun _ => L.mem ⟨0, by omega⟩
            complete := fun d hd hfd => by
              obtain ⟨r, hr⟩ := L.complete d hd hfd
              have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
              exact ⟨0, hr0 ▸ hr⟩ }
        obtain ⟨hmix, hcore1⟩ := L1.single ht
        have ha : (!(ctx.f1E v).isEmpty) = true := ha_iff.mpr (hmix (!flip))
        have hb : (!(ctx.f2E v).isEmpty) = true := hb_iff.mpr (hmix flip)
        refine ⟨2, by simp [bookAt, hnf1, ha, hb, fastBook], hpass_of_core 2 fun x => ?_⟩
        have hbit : (2 : ℕ).testBit (Bundles.Profile.key fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (L.v r))) = Bool.xor flip (x (L.v ⟨0, by omega⟩)) := by
          have hlt : Bundles.Profile.key (fun r : Fin (ctx.freeE v).length =>
              Bool.xor flip (x (L.v r))) < 2 :=
            (Bundles.Profile.key_lt _).trans_eq (by rw [hnf1]; rfl)
          have hb0 := Bundles.Profile.key_bit (fun r : Fin (ctx.freeE v).length =>
            Bool.xor flip (x (L.v r))) ⟨0, by omega⟩
          interval_cases hk : Bundles.Profile.key (fun r : Fin (ctx.freeE v).length =>
              Bool.xor flip (x (L.v r)))
          · simp at hb0
            cases flip <;> cases hx0 : x (L.v ⟨0, by omega⟩) <;> simp [hx0] at hb0 ⊢
          · simp at hb0
            cases flip <;> cases hx0 : x (L.v ⟨0, by omega⟩) <;> simp [hx0] at hb0 ⊢ <;> decide
        rw [hbit]; exact congrArg (Bool.xor flip) (hcore1 x).symm
      · have hn234 : (ctx.freeE v).length = 2 ∨ (ctx.freeE v).length = 3 ∨ (ctx.freeE v).length = 4 := by omega
        obtain ⟨m0, hm0_mem, hm0_eq⟩ := L.selected ht hn234
        have hfpT : forcePresent p t (F.v v) true = if flip then !(ctx.f2E v).isEmpty else !(ctx.f1E v).isEmpty := by
          cases flip
          · exact Bool.eq_iff_iff.mpr (force_iff.trans ha_iff.symm)
          · exact Bool.eq_iff_iff.mpr (force_iff.trans hb_iff.symm)
        have hfpF : forcePresent p t (F.v v) false = if flip then !(ctx.f1E v).isEmpty else !(ctx.f2E v).isEmpty := by
          cases flip
          · exact Bool.eq_iff_iff.mpr (force_iff.trans hb_iff.symm)
          · exact Bool.eq_iff_iff.mpr (force_iff.trans ha_iff.symm)
        rw [hfpT, hfpF] at hm0_mem
        cases flip
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm0_mem
          have hmem_fb : m0 ∈ bookAt ctx v :=
            mem_fastBook_of_freeBook _ hn234 _ _ hm0_mem
          refine ⟨m0, hmem_fb, hpass_of_core m0 fun x => ?_⟩
          simpa [Function.comp_def] using hm0_eq x
        · simp only [↓reduceIte] at hm0_mem
          have hmem_ba : m0 ∈ fastBook (ctx.freeE v).length (!(ctx.f2E v).isEmpty) (!(ctx.f1E v).isEmpty) :=
            mem_fastBook_of_freeBook _ hn234 _ _ hm0_mem
          have hmem_fb : revGate (ctx.freeE v).length m0 ∈ bookAt ctx v :=
            revGate_mem_fastBook _ hn234 _ _ hmem_ba
          refine ⟨revGate (ctx.freeE v).length m0, hmem_fb, hpass_of_core _ fun x => ?_⟩
          have hz_lt : Bundles.Profile.key (fun r : Fin (ctx.freeE v).length => !(x (L.v r))) <
              1 <<< (ctx.freeE v).length := by
            rw [Nat.shiftLeft_eq, one_mul]; exact Bundles.Profile.key_lt _
          have hr := revGate_testBit (m := m0) hz_lt
          rw [key_not_eq (ctx.freeE v).length (fun r => x (L.v r))] at hr
          have hx' : m0.testBit (Bundles.Profile.key fun r => x (L.v r)) = coreGate p t (F.v v) x := hm0_eq x
          simpa [hx'] using hr
  choose m hm_mem hm_pass using hvertex
  have hmono : ∀ v : Fin 7, risingMask (ctx.freeE v).length (m v) = true := fun v =>
    rising_of_fastBook _ (hfree_le v) _ _ (m v) (hm_mem v)
  refine ⟨m, {
    ht := ht
    F := F
    hfree := hfree_le
    hmono := hmono
    hH := fun x hx si sj hlt heq => by
      rw [read_syncPair_H g code m hfree_le si sj hlt]
      have hsync_val (e : Fin 11) :
          x (edgeAxis F (drop11 sj (syncIdx si sj hlt e))) = x (edgeAxis F e) := by
        by_cases hes : e = sj
        · rw [hes, syncIdx_sj, ← syncIdx_si si sj hlt, drop11_syncIdx_of_ne si sj hlt hlt.ne]
          exact heq
        · rw [drop11_syncIdx_of_ne si sj hlt hes]
      refine ⟨fun e he1 => ?_, fun v => ?_⟩
      · rw [hsync_val e, ((hlab_1 e).mp he1) x hx]; cases flip <;> rfl
      · rcases (hm_pass v).1 x hx with ⟨e, he2, hxe⟩ | hcore
        · exact .inl ⟨e, he2, by rw [hsync_val e]; exact hxe⟩
        · refine .inr ?_
          have hfeq : (fun r : Fin (ctx.freeE v).length =>
              Bool.xor flip (x (edgeAxis F (drop11 sj (syncIdx si sj hlt ((ctx.freeE v)[r.val]'r.isLt)))))) =
              (fun r : Fin (ctx.freeE v).length =>
                Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) := by
            funext r; rw [hsync_val]
          rw [hfeq]; exact hcore
    hT := fun x hx si sj hlt heq => by
      rw [read_syncPair_T g code m hfree_le si sj hlt]
      have hsync_val (e : Fin 11) :
          x (edgeAxis F (drop11 sj (syncIdx si sj hlt e))) = x (edgeAxis F e) := by
        by_cases hes : e = sj
        · rw [hes, syncIdx_sj, ← syncIdx_si si sj hlt, drop11_syncIdx_of_ne si sj hlt hlt.ne]
          exact heq
        · rw [drop11_syncIdx_of_ne si sj hlt hes]
      refine ⟨fun e he2 => ?_, fun v => ?_⟩
      · rw [hsync_val e, ((hlab_2 e).mp he2) x hx]; cases flip <;> rfl
      · rcases (hm_pass v).2 x hx with ⟨e, he1, hxe⟩ | hcore
        · exact .inl ⟨e, he1, by rw [hsync_val e]; exact hxe⟩
        · refine .inr ?_
          have hfeq : (fun r : Fin (ctx.freeE v).length =>
              Bool.xor flip (x (edgeAxis F (drop11 sj (syncIdx si sj hlt ((ctx.freeE v)[r.val]'r.isLt)))))) =
              (fun r : Fin (ctx.freeE v).length =>
                Bool.xor flip (x (edgeAxis F ((ctx.freeE v)[r.val]'r.isLt)))) := by
            funext r; rw [hsync_val]
          rw [hfeq]; exact hcore
  }, hm_mem, rfl⟩

/-! ## 4. `TipCond` Bridge, `Aut(G10)` Symmetry for `ElevenSWAR05`, and Dispatch of All 12 Analytic IDs -/

private lemma tipCond_of_edge {p : Bias} {t : Tab} {w j : ℝ} {g : Fin 22}
    (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j) < value 7)
    (F : Frame11 p g) (flip : Bool) (code : ℕ)
    (hcode : ∀ e : Fin 11, edgeLab code e = flipLab flip (actualLab p t F e))
    {v u0 u1 : Fin 7} {e0 e1 eb : Fin 11}
    (htip : (v, u0, u1, e0, e1, eb) ∈ tipInfo g)
    {sj : Fin 11} (i0 i1 : Idx) (isF1 : Bool)
    (hd0 : drop11 sj i0 = e0) (hd1 : drop11 sj i1 = e1)
    (hf1 : (edgeLab code e0 == 1) = isF1) :
    TipCond (fun k => (qEff flip F (drop11 sj k) : ℝ)) i0 i1 isF1 := by
  obtain ⟨r, _, _, _, he0, he1, heb, hTip⟩ := tip_triangle F htip
  obtain ⟨hfree_eb, col, hf0, hf1'⟩ := Wire.remaining_tip ht hj he hv r hTip
    (he0.symm ▸ edgeAxis_live F e0) (he1.symm ▸ edgeAxis_live F e1)
  have hLive : Live p t r col :=
    ⟨hTip, he0.symm ▸ edgeAxis_live F e0, he1.symm ▸ edgeAxis_live F e1, hfree_eb, hf0, hf1'⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := TipPair.interval hLive ht
  rw [he0] at h1 h3 h4; rw [he1] at h2 h3 h4
  have hl0 : edgeLab code e0 = flipLab flip (actualLab p t F e0) := hcode e0
  have hcol_eq : col = if isF1 then !flip else flip := by
    have hact : actualLab p t F e0 = if col then 1 else 2 := by
      cases col
      · exact (actualLab_iff ht F e0).2.1.mpr (he0 ▸ hf0)
      · exact (actualLab_iff ht F e0).1.mpr (he0 ▸ hf0)
    rw [hact] at hl0
    cases col <;> cases flip <;> cases isF1 <;> simp_all [flipLab]
  have hprob_eq (e : Fin 11) :
      prob (p (edgeAxis F e)) col = if isF1 then (qEff flip F e : ℝ) else 1 - (qEff flip F e : ℝ) := by
    rw [hcol_eq]; unfold qEff flipI
    cases isF1 <;> cases flip <;> simp [prob]
  unfold TipCond
  dsimp only
  rw [hd0, hd1, ← hprob_eq e0, ← hprob_eq e1]
  exact ⟨h1, h2, h3, h4⟩

private def tauA : Fin 7 → Fin 7 := ![0, 3, 4, 1, 2, 6, 5]
private def tauB : Fin 7 → Fin 7 := ![0, 1, 2, 4, 3, 5, 6]
private def tauC : Fin 7 → Fin 7 := ![0, 2, 1, 3, 4, 5, 6]

private lemma tauA_aut : isAut 10 tauA = true := by decide
private lemma tauB_aut : isAut 10 tauB = true := by decide
private lemma tauC_aut : isAut 10 tauC = true := by decide

private lemma tauA_code : applyAutCode 10 tauA false 4 = 4 := by decide
private lemma tauB_code : applyAutCode 10 tauB false 4 = 4 := by decide
private lemma tauC_code : applyAutCode 10 tauC false 4 = 4 := by decide

private lemma maj232_symm (a b c : Bool) (π : Fin 3 → Fin 3) (hbij : Function.Bijective π) :
    (232 : ℕ).testBit (Bundles.Profile.key (fun r : Fin 3 => ![a, b, c] (π r))) =
    (232 : ℕ).testBit (Bundles.Profile.key ![a, b, c]) := by
  have hall : ∀ (a b c : Bool) (p0 p1 p2 : Fin 3),
      p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
      (232 : ℕ).testBit (Bundles.Profile.key ![ ![a, b, c] p0, ![a, b, c] p1, ![a, b, c] p2 ]) =
      (232 : ℕ).testBit (Bundles.Profile.key ![a, b, c]) := by decide
  have hfn : (fun r : Fin 3 => ![a, b, c] (π r)) = ![ ![a, b, c] (π 0), ![a, b, c] (π 1), ![a, b, c] (π 2) ] := by
    funext r; fin_cases r <;> rfl
  rw [hfn]
  exact hall a b c (π 0) (π 1) (π 2) (hbij.1.ne (by decide)) (hbij.1.ne (by decide)) (hbij.1.ne (by decide))

private lemma key_congr_len {n1 n2 : ℕ} (hn : n1 = n2) (f1 : Fin n1 → Bool) (f2 : Fin n2 → Bool)
    (hf : ∀ i : Fin n1, f1 i = f2 ⟨i.val, hn ▸ i.isLt⟩) :
    Bundles.Profile.key f1 = Bundles.Profile.key f2 := by
  subst hn; exact congrArg Bundles.Profile.key (funext hf)

set_option maxHeartbeats 800000 in
private lemma g10_4_spec_reindex_side {p : Bias} {t : Tab} {w : ℝ} {flip : Bool}
    (S : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip)
    (τ : Fin 7 → Fin 7) (hτ : isAut 10 τ = true) (hcode : applyAutCode 10 τ false 4 = 4)
    (bH : Bool) (x : Roll) (hx : Wins t p (if bH then !flip else flip) x)
    (si sj : Fin 11) (hlt : si < sj)
    (heq : x (edgeAxis (reindexFrame S.F τ hτ) si) = x (edgeAxis (reindexFrame S.F τ hτ) sj)) :
    read (if bH then (syncPair (mkCodeCtx 10 4) ElevenSWAR05.mVec si sj hlt).1
          else (syncPair (mkCodeCtx 10 4) ElevenSWAR05.mVec si sj hlt).2)
      (fun k => Bool.xor flip (x (edgeAxis (reindexFrame S.F τ hτ) (drop11 sj k)))) = true := by
  set F' := reindexFrame S.F τ hτ
  have h_ep_inj : Function.Injective (autEdge 10 τ) := fun e1 e2 h => by
    have h1 := edgeAxis_reindex S.F τ hτ e1
    have h2 := edgeAxis_reindex S.F τ hτ e2
    rw [h, ← h2] at h1
    exact edgeAxis_inj F' h1
  have hlab_pres (e : Fin 11) : edgeLab 4 (autEdge 10 τ e) = edgeLab 4 e := by
    have := edgeLab_applyAutCode 10 τ false 4 e
    rw [hcode] at this
    simpa [flipLab] using this.symm
  have h_ctx_free_len (v : Fin 7) : ((mkCodeCtx 10 4).freeE v).length = if v = 0 then 0 else 3 := by
    fin_cases v <;> decide
  have h_tau0 : τ 0 = 0 := by
    by_contra hne
    have h0 : ((mkCodeCtx 10 4).freeE 0).length = 0 := by decide
    have h1 : ((mkCodeCtx 10 4).freeE (τ 0)).length = 3 := by rw [h_ctx_free_len, if_neg hne]
    -- Every edge incident to τ 0 is the image under autEdge of an edge incident to 0, hence forced!
    have hmem : ∀ e ∈ (mkCodeCtx 10 4).freeE (τ 0), False := fun e he => by
      simp only [mkCodeCtx, List.mem_filter, beq_iff_eq] at he
      have hsurj_e : Function.Surjective (autEdge 10 τ) :=
        Finite.injective_iff_surjective.mp h_ep_inj
      obtain ⟨e0, rfl⟩ := hsurj_e e
      have hinc0 : e0 ∈ incEdges 10 0 := by
        have hp := (ports_eq_incEdges S.F (τ 0) (edgeAxis F' e0)).mpr ⟨autEdge 10 τ e0, he.1, (edgeAxis_reindex S.F τ hτ e0).symm⟩
        obtain ⟨e0', he0', hax⟩ := (ports_eq_incEdges F' 0 (edgeAxis F' e0)).mp hp
        rwa [edgeAxis_inj F' hax] at he0'
      have hl0 : edgeLab 4 e0 = 0 := by rw [← hlab_pres e0]; exact he.2
      have hno0 : ∀ x ∈ incEdges 10 0, edgeLab 4 x ≠ 0 := by decide
      exact hno0 e0 hinc0 hl0
    cases hfe : (mkCodeCtx 10 4).freeE (τ 0) with
    | nil => rw [hfe] at h1; simp at h1
    | cons x _ => exact hmem x (by rw [hfe]; exact List.mem_cons_self)
  set e1 := autEdge 10 τ si
  set e2 := autEdge 10 τ sj
  have he12_ne : e1 ≠ e2 := h_ep_inj.ne hlt.ne
  set si' := if e1 < e2 then e1 else e2
  set sj' := if e1 < e2 then e2 else e1
  have hlt' : si' < sj' := by
    dsimp only [si', sj']; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) he12_ne.symm
  have heq' : x (edgeAxis S.F si') = x (edgeAxis S.F sj') := by
    have h0 : x (edgeAxis S.F e1) = x (edgeAxis S.F e2) := by
      rw [← edgeAxis_reindex S.F τ hτ si, ← edgeAxis_reindex S.F τ hτ sj]; exact heq
    dsimp only [si', sj']; split_ifs; exact h0; exact h0.symm
  have hsync_F' (e : Fin 11) :
      x (edgeAxis F' (drop11 sj (syncIdx si sj hlt e))) = x (edgeAxis F' e) := by
    by_cases hes : e = sj
    · rw [hes, syncIdx_sj, ← syncIdx_si si sj hlt, drop11_syncIdx_of_ne si sj hlt hlt.ne]; exact heq
    · rw [drop11_syncIdx_of_ne si sj hlt hes]
  have hsync_S (e : Fin 11) :
      x (edgeAxis S.F (drop11 sj' (syncIdx si' sj' hlt' e))) = x (edgeAxis S.F e) := by
    by_cases hes : e = sj'
    · rw [hes, syncIdx_sj, ← syncIdx_si si' sj' hlt', drop11_syncIdx_of_ne si' sj' hlt' hlt'.ne]; exact heq'
    · rw [drop11_syncIdx_of_ne si' sj' hlt' hes]
  have hfree_map (v : Fin 7) (hv : v ≠ 0) :
      ∃ π : Fin ((mkCodeCtx 10 4).freeE v).length → Fin ((mkCodeCtx 10 4).freeE (τ v)).length,
        Function.Bijective π ∧
        ∀ r, autEdge 10 τ (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt) =
          ((mkCodeCtx 10 4).freeE (τ v))[(π r).val]'(π r).isLt := by
    have hmem (r : Fin ((mkCodeCtx 10 4).freeE v).length) :
        autEdge 10 τ (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt) ∈ (mkCodeCtx 10 4).freeE (τ v) := by
      have hm := List.getElem_mem r.isLt
      simp only [mkCodeCtx, List.mem_filter, beq_iff_eq] at hm ⊢
      refine ⟨?_, (hlab_pres _).trans hm.2⟩
      have hp := (ports_eq_incEdges F' v _).mpr ⟨_, hm.1, rfl⟩
      rw [edgeAxis_reindex S.F τ hτ] at hp
      obtain ⟨e', he', hax⟩ := (ports_eq_incEdges S.F (τ v) _).mp hp
      rwa [edgeAxis_inj S.F hax] at he'
    have hex (r : Fin ((mkCodeCtx 10 4).freeE v).length) :
        ∃ k : Fin ((mkCodeCtx 10 4).freeE (τ v)).length,
          ((mkCodeCtx 10 4).freeE (τ v))[k.val]'k.isLt =
            autEdge 10 τ (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt) := by
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (hmem r)
      exact ⟨⟨k, hk⟩, he⟩
    choose π hπ using hex
    have hnd1 : ((mkCodeCtx 10 4).freeE v).Nodup := ((List.nodup_finRange 11).filter _).filter _
    have hinj : Function.Injective π := fun r1 r2 h => by
      have h1 : autEdge 10 τ (((mkCodeCtx 10 4).freeE v)[r1.val]'r1.isLt) =
          autEdge 10 τ (((mkCodeCtx 10 4).freeE v)[r2.val]'r2.isLt) := by
        rw [← hπ r1, h, hπ r2]
      have h2 := h_ep_inj h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp h2)
    have hcard_eq : ((mkCodeCtx 10 4).freeE v).length = ((mkCodeCtx 10 4).freeE (τ v)).length := by
      have htv : τ v ≠ 0 := fun h => hv ((isAut_bijective hτ).1 (h.trans h_tau0.symm))
      rw [h_ctx_free_len v, h_ctx_free_len (τ v), if_neg hv, if_neg htv]
    have hsurj : Function.Surjective π := by
      let e : Fin ((mkCodeCtx 10 4).freeE v).length ≃ Fin ((mkCodeCtx 10 4).freeE (τ v)).length :=
        finCongr hcard_eq
      have hinj' : Function.Injective (e.symm ∘ π) := e.symm.injective.comp hinj
      have hsurj' : Function.Surjective (e.symm ∘ π) := Finite.injective_iff_surjective.mp hinj'
      intro y; obtain ⟨r, hr⟩ := hsurj' (e.symm y); exact ⟨r, e.symm.injective hr⟩
    exact ⟨π, ⟨hinj, hsurj⟩, fun r => (hπ r).symm⟩
  have hcore_eq (v : Fin 7) (hv : v ≠ 0) :
      (ElevenSWAR05.mVec v).testBit (Bundles.Profile.key fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
        Bool.xor flip (x (edgeAxis F' (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))) =
      (ElevenSWAR05.mVec (τ v)).testBit (Bundles.Profile.key fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
        Bool.xor flip (x (edgeAxis S.F (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))) := by
    have htv : τ v ≠ 0 := fun h => hv ((isAut_bijective hτ).1 (h.trans h_tau0.symm))
    have hmv1 : ElevenSWAR05.mVec v = 232 := by fin_cases v <;> simp_all [ElevenSWAR05.mVec]
    have hmv2 : ElevenSWAR05.mVec (τ v) = 232 := by
      generalize hw : τ v = w at htv ⊢; fin_cases w <;> simp_all [ElevenSWAR05.mVec]
    rw [hmv1, hmv2]
    obtain ⟨π, hπ_bij, hπ_eq⟩ := hfree_map v hv
    have hl1 : ((mkCodeCtx 10 4).freeE v).length = 3 := by rw [h_ctx_free_len v, if_neg hv]
    have hl2 : ((mkCodeCtx 10 4).freeE (τ v)).length = 3 := by rw [h_ctx_free_len (τ v), if_neg htv]
    let g1 : Fin 3 → Bool := fun r =>
      Bool.xor flip (x (edgeAxis F' (((mkCodeCtx 10 4).freeE v)[r.val]'(by omega))))
    let g2 : Fin 3 → Bool := fun r =>
      Bool.xor flip (x (edgeAxis S.F (((mkCodeCtx 10 4).freeE (τ v))[r.val]'(by omega))))
    have hk1 : Bundles.Profile.key (fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
        Bool.xor flip (x (edgeAxis F' (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))) =
        Bundles.Profile.key g1 := key_congr_len hl1 _ _ fun _ => rfl
    have hk2 : Bundles.Profile.key (fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
        Bool.xor flip (x (edgeAxis S.F (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))) =
        Bundles.Profile.key g2 := key_congr_len hl2 _ _ fun _ => rfl
    rw [hk1, hk2]
    let π3 : Fin 3 → Fin 3 := fun r => ⟨(π ⟨r.val, by omega⟩).val, by omega⟩
    have hπ3_bij : Function.Bijective π3 := by
      have hinj : Function.Injective π3 := fun r1 r2 h => by
        have hv' : (π ⟨r1.val, by omega⟩).val = (π ⟨r2.val, by omega⟩).val :=
          congrArg (Fin.val : Fin 3 → ℕ) h
        have h1 : (⟨r1.val, by omega⟩ : Fin ((mkCodeCtx 10 4).freeE v).length) =
            ⟨r2.val, by omega⟩ := hπ_bij.1 (Fin.ext hv')
        exact Fin.ext (congrArg (Fin.val : Fin ((mkCodeCtx 10 4).freeE v).length → ℕ) h1)
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hg_eq : g1 = fun r => ![g2 0, g2 1, g2 2] (π3 r) := by
      funext r
      have hr_eq := hπ_eq ⟨r.val, by omega⟩
      have h23 : ![g2 0, g2 1, g2 2] (π3 r) = g2 (π3 r) := by
        generalize hq : π3 r = q; fin_cases q <;> rfl
      rw [h23]
      dsimp only [g1, g2, π3]
      rw [edgeAxis_reindex S.F τ hτ, hr_eq]
    have hg2_vec : g2 = ![g2 0, g2 1, g2 2] := by funext r; fin_cases r <;> rfl
    rw [hg_eq, hg2_vec]
    exact maj232_symm (g2 0) (g2 1) (g2 2) π3 hπ3_bij
  cases bH
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
    have hS := S.hT x hx si' sj' hlt' heq'
    rw [read_syncPair_T 10 4 ElevenSWAR05.mVec S.hfree si' sj' hlt'] at hS
    rw [read_syncPair_T 10 4 ElevenSWAR05.mVec S.hfree si sj hlt]
    refine ⟨fun e he2 => by
      rw [hsync_F' e, edgeAxis_reindex S.F τ hτ]
      have := hS.1 (autEdge 10 τ e) ((hlab_pres e).trans he2)
      rwa [hsync_S] at this, fun v => ?_⟩
    rcases hS.2 (τ v) with ⟨e, he1, hxe⟩ | hcore
    · rw [hsync_S] at hxe
      simp only [mkCodeCtx, List.mem_filter, beq_iff_eq] at he1
      have hsurj_e : Function.Surjective (autEdge 10 τ) := Finite.injective_iff_surjective.mp h_ep_inj
      obtain ⟨e0, rfl⟩ := hsurj_e e
      have he0_inc : e0 ∈ incEdges 10 v := by
        have hp := (ports_eq_incEdges S.F (τ v) (edgeAxis F' e0)).mpr ⟨autEdge 10 τ e0, he1.1, (edgeAxis_reindex S.F τ hτ e0).symm⟩
        obtain ⟨e0', he0', hax⟩ := (ports_eq_incEdges F' v (edgeAxis F' e0)).mp hp
        rwa [edgeAxis_inj F' hax] at he0'
      refine .inl ⟨e0, ?_, ?_⟩
      · simp only [mkCodeCtx, List.mem_filter, beq_iff_eq]
        exact ⟨he0_inc, (hlab_pres e0).symm.trans he1.2⟩
      · rw [hsync_F' e0, edgeAxis_reindex S.F τ hτ]; exact hxe
    · refine .inr ?_
      have hfeq1 : (fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
          Bool.xor flip (x (edgeAxis F' (drop11 sj (syncIdx si sj hlt (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))))) =
          (fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
            Bool.xor flip (x (edgeAxis F' (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))) := by
        funext r; rw [hsync_F']
      have hfeq2 : (fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
          Bool.xor flip (x (edgeAxis S.F (drop11 sj' (syncIdx si' sj' hlt' (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))))) =
          (fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
            Bool.xor flip (x (edgeAxis S.F (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))) := by
        funext r; rw [hsync_S]
      rw [hfeq2] at hcore; rw [hfeq1]
      by_cases hv0 : v = 0
      · subst hv0; rw [h_tau0] at hcore; exact hcore
      · rw [hcore_eq v hv0]; exact hcore
  · simp only [↓reduceIte] at hx ⊢
    have hS := S.hH x hx si' sj' hlt' heq'
    rw [read_syncPair_H 10 4 ElevenSWAR05.mVec S.hfree si' sj' hlt'] at hS
    rw [read_syncPair_H 10 4 ElevenSWAR05.mVec S.hfree si sj hlt]
    refine ⟨fun e he1 => by
      rw [hsync_F' e, edgeAxis_reindex S.F τ hτ]
      have := hS.1 (autEdge 10 τ e) ((hlab_pres e).trans he1)
      rwa [hsync_S] at this, fun v => ?_⟩
    rcases hS.2 (τ v) with ⟨e, he2, hxe⟩ | hcore
    · rw [hsync_S] at hxe
      simp only [mkCodeCtx, List.mem_filter, beq_iff_eq] at he2
      have hsurj_e : Function.Surjective (autEdge 10 τ) := Finite.injective_iff_surjective.mp h_ep_inj
      obtain ⟨e0, rfl⟩ := hsurj_e e
      have he0_inc : e0 ∈ incEdges 10 v := by
        have hp := (ports_eq_incEdges S.F (τ v) (edgeAxis F' e0)).mpr ⟨autEdge 10 τ e0, he2.1, (edgeAxis_reindex S.F τ hτ e0).symm⟩
        obtain ⟨e0', he0', hax⟩ := (ports_eq_incEdges F' v (edgeAxis F' e0)).mp hp
        rwa [edgeAxis_inj F' hax] at he0'
      refine .inl ⟨e0, ?_, ?_⟩
      · simp only [mkCodeCtx, List.mem_filter, beq_iff_eq]
        exact ⟨he0_inc, (hlab_pres e0).symm.trans he2.2⟩
      · rw [hsync_F' e0, edgeAxis_reindex S.F τ hτ]; exact hxe
    · refine .inr ?_
      have hfeq1 : (fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
          Bool.xor flip (x (edgeAxis F' (drop11 sj (syncIdx si sj hlt (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))))) =
          (fun r : Fin ((mkCodeCtx 10 4).freeE v).length =>
            Bool.xor flip (x (edgeAxis F' (((mkCodeCtx 10 4).freeE v)[r.val]'r.isLt)))) := by
        funext r; rw [hsync_F']
      have hfeq2 : (fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
          Bool.xor flip (x (edgeAxis S.F (drop11 sj' (syncIdx si' sj' hlt' (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))))) =
          (fun r : Fin ((mkCodeCtx 10 4).freeE (τ v)).length =>
            Bool.xor flip (x (edgeAxis S.F (((mkCodeCtx 10 4).freeE (τ v))[r.val]'r.isLt)))) := by
        funext r; rw [hsync_S]
      rw [hfeq2] at hcore; rw [hfeq1]
      by_cases hv0 : v = 0
      · subst hv0; rw [h_tau0] at hcore; exact hcore
      · rw [hcore_eq v hv0]; exact hcore

private def g10_4_spec_reindex {p : Bias} {t : Tab} {w : ℝ} {flip : Bool}
    (S : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip)
    (τ : Fin 7 → Fin 7) (hτ : isAut 10 τ = true) (hcode : applyAutCode 10 τ false 4 = 4) :
    ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip :=
  { ht := S.ht
    F := reindexFrame S.F τ hτ
    hfree := S.hfree
    hmono := S.hmono
    hH := fun x hx si sj hlt heq => g10_4_spec_reindex_side S τ hτ hcode true x hx si sj hlt heq
    hT := fun x hx si sj hlt heq => g10_4_spec_reindex_side S τ hτ hcode false x hx si sj hlt heq }

private lemma qEff_reindex {p : Bias} {g : Fin 22} (F : Frame11 p g) (τ : Fin 7 → Fin 7)
    (hτ : isAut g τ = true) (flip : Bool) (e : Fin 11) :
    qEff flip (reindexFrame F τ hτ) e = qEff flip F (autEdge g τ e) := by
  unfold qEff; rw [edgeAxis_reindex]

private lemma kill_analytic {p : Bias} {t : Tab} {w j : ℝ} {g : Fin 22} {code : ℕ}
    {m : Fin 7 → ℕ} {flip : Bool} {id : ℕ}
    (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j) < value 7)
    (S : ElevenSpec p t w g code m flip)
    (hcode : ∀ e : Fin 11, edgeLab code e = flipLab flip (actualLab p t S.F e))
    (hana : isAnalytic g code m id = true) : False := by
  have hmk_m {a0 a1 a2 a3 a4 a5 a6 : ℕ}
      (h : (((((m 0 = a0 ∧ m 1 = a1) ∧ m 2 = a2) ∧ m 3 = a3) ∧ m 4 = a4) ∧ m 5 = a5) ∧ m 6 = a6) :
      m = ![a0, a1, a2, a3, a4, a5, a6] := by
    funext i; fin_cases i
    · exact h.1.1.1.1.1.1
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have htips_auto (g0 : Fin 22) (code0 : ℕ) (m0 : Fin 7 → ℕ)
      (S0 : ElevenSpec p t w g0 code0 m0 flip)
      (hcode0 : ∀ e : Fin 11, edgeLab code0 e = flipLab flip (actualLab p t S0.F e))
      (si0 sj0 : Fin 11) (tips : List (Idx × Idx × Bool))
      (hall : tips.all (fun tp =>
        (tipInfo g0).any fun (_, _, _, e0, e1, _) =>
          drop11 sj0 tp.1 != si0 && drop11 sj0 tp.2.1 != si0 &&
          drop11 sj0 tp.1 == e0 && drop11 sj0 tp.2.1 == e1 &&
          (edgeLab code0 e0 == 1) == tp.2.2) = true) :
      ∀ tp ∈ tips, drop11 sj0 tp.1 ≠ si0 ∧ drop11 sj0 tp.2.1 ≠ si0 ∧
        TipCond (fun k => (qEff flip S0.F (drop11 sj0 k) : ℝ)) tp.1 tp.2.1 tp.2.2 := by
    intro tp htp
    have h1 := List.all_eq_true.mp hall tp htp
    obtain ⟨⟨v, u0, u1, e0, e1, eb⟩, ht_mem, ht_ok⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht_ok
    exact ⟨ht_ok.1.1.1.1, ht_ok.1.1.1.2,
      tipCond_of_edge ht hj he hv S0.F flip code0 hcode0 ht_mem tp.1 tp.2.1 tp.2.2
        ht_ok.1.1.2 ht_ok.1.2 ht_ok.2⟩
  match id with
  | 0 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 0 := Fin.ext hana.1.1
    have hc : code = 729 := hana.1.2
    have hm : m = ElevenSWAR00.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR00.analytic_false S (htips_auto 0 729 _ S hcode _ _ _ (by decide))
  | 1 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 0 := Fin.ext hana.1.1
    have hc : code = 729 := hana.1.2
    have hm : m = ElevenSWAR01.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR01.analytic_false S (htips_auto 0 729 _ S hcode _ _ _ (by decide))
  | 2 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 1 := Fin.ext hana.1.1
    have hc : code = 61330 := hana.1.2
    have hm : m = ElevenSWAR02.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR02.analytic_false S (htips_auto 1 61330 _ S hcode _ _ _ (by decide))
  | 3 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 2 := Fin.ext hana.1.1
    have hc : code = 3267 := hana.1.2
    have hm : m = ElevenSWAR03.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR03.analytic_false S (htips_auto 2 3267 _ S hcode _ _ _ (by decide))
  | 4 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 2 := Fin.ext hana.1.1
    have hc : code = 65583 := hana.1.2
    have hm : m = ElevenSWAR04.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR04.analytic_false S (htips_auto 2 65583 _ S hcode _ _ _ (by decide))
  | 5 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 10 := Fin.ext hana.1.1
    have hc : code = 4 := hana.1.2
    have hm : m = ElevenSWAR05.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    -- Apply C₂ × C₂ × C₂ symmetry of (G10, code = 4, m = [1, 232, ..., 232])!
    have hcode_re (S0 : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip)
        (hc0 : ∀ e, edgeLab 4 e = flipLab flip (actualLab p t S0.F e))
        (τ : Fin 7 → Fin 7) (hτ : isAut 10 τ = true) (htc : applyAutCode 10 τ false 4 = 4) :
        ∀ e, edgeLab 4 e = flipLab flip (actualLab p t (reindexFrame S0.F τ hτ) e) := fun e => by
      have ha : actualLab p t (reindexFrame S0.F τ hτ) e = actualLab p t S0.F (autEdge 10 τ e) := by
        unfold actualLab; rw [edgeAxis_reindex]
      rw [ha, ← hc0 (autEdge 10 τ e)]
      have h1 := edgeLab_applyAutCode 10 τ false 4 e
      rw [htc] at h1; simpa [flipLab] using h1
    -- Step 1: enforce q0 ≤ q1 via tauA
    obtain ⟨S1, hc1, h01⟩ :
        ∃ S1 : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip,
          (∀ e, edgeLab 4 e = flipLab flip (actualLab p t S1.F e)) ∧
          (qEff flip S1.F 0 : ℝ) ≤ (qEff flip S1.F 1 : ℝ) := by
      rcases le_total (qEff flip S.F 0 : ℝ) (qEff flip S.F 1 : ℝ) with h | h
      · exact ⟨S, hcode, h⟩
      · refine ⟨g10_4_spec_reindex S tauA tauA_aut tauA_code,
          hcode_re S hcode tauA tauA_aut tauA_code, ?_⟩
        change (qEff flip (reindexFrame S.F tauA tauA_aut) 0 : ℝ) ≤
          (qEff flip (reindexFrame S.F tauA tauA_aut) 1 : ℝ)
        rw [qEff_reindex, qEff_reindex]
        have ha0 : autEdge 10 tauA 0 = 1 := by decide
        have ha1 : autEdge 10 tauA 1 = 0 := by decide
        rw [ha0, ha1]; exact h
    -- Step 2: enforce q8 ≤ q9 via tauB (fixing 0, 1)
    obtain ⟨S2, hc2, h01', h89⟩ :
        ∃ S2 : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip,
          (∀ e, edgeLab 4 e = flipLab flip (actualLab p t S2.F e)) ∧
          (qEff flip S2.F 0 : ℝ) ≤ (qEff flip S2.F 1 : ℝ) ∧
          (qEff flip S2.F 8 : ℝ) ≤ (qEff flip S2.F 9 : ℝ) := by
      rcases le_total (qEff flip S1.F 8 : ℝ) (qEff flip S1.F 9 : ℝ) with h | h
      · exact ⟨S1, hc1, h01, h⟩
      · refine ⟨g10_4_spec_reindex S1 tauB tauB_aut tauB_code,
          hcode_re S1 hc1 tauB tauB_aut tauB_code, ?_, ?_⟩
        · change (qEff flip (reindexFrame S1.F tauB tauB_aut) 0 : ℝ) ≤
            (qEff flip (reindexFrame S1.F tauB tauB_aut) 1 : ℝ)
          rw [qEff_reindex, qEff_reindex]
          have hb0 : autEdge 10 tauB 0 = 0 := by decide
          have hb1 : autEdge 10 tauB 1 = 1 := by decide
          rw [hb0, hb1]; exact h01
        · change (qEff flip (reindexFrame S1.F tauB tauB_aut) 8 : ℝ) ≤
            (qEff flip (reindexFrame S1.F tauB tauB_aut) 9 : ℝ)
          rw [qEff_reindex, qEff_reindex]
          have hb8 : autEdge 10 tauB 8 = 9 := by decide
          have hb9 : autEdge 10 tauB 9 = 8 := by decide
          rw [hb8, hb9]; exact h
    -- Step 3: enforce q2 ≤ q5 via tauC (fixing 0, 1, 8, 9)
    obtain ⟨S3, hc3, h01'', h89', h25⟩ :
        ∃ S3 : ElevenSpec p t w 10 4 ElevenSWAR05.mVec flip,
          (∀ e, edgeLab 4 e = flipLab flip (actualLab p t S3.F e)) ∧
          (qEff flip S3.F 0 : ℝ) ≤ (qEff flip S3.F 1 : ℝ) ∧
          (qEff flip S3.F 8 : ℝ) ≤ (qEff flip S3.F 9 : ℝ) ∧
          (qEff flip S3.F 2 : ℝ) ≤ (qEff flip S3.F 5 : ℝ) := by
      rcases le_total (qEff flip S2.F 2 : ℝ) (qEff flip S2.F 5 : ℝ) with h | h
      · exact ⟨S2, hc2, h01', h89, h⟩
      · refine ⟨g10_4_spec_reindex S2 tauC tauC_aut tauC_code,
          hcode_re S2 hc2 tauC tauC_aut tauC_code, ?_, ?_, ?_⟩
        · change (qEff flip (reindexFrame S2.F tauC tauC_aut) 0 : ℝ) ≤
            (qEff flip (reindexFrame S2.F tauC tauC_aut) 1 : ℝ)
          rw [qEff_reindex, qEff_reindex]
          have hc0 : autEdge 10 tauC 0 = 0 := by decide
          have hc1' : autEdge 10 tauC 1 = 1 := by decide
          rw [hc0, hc1']; exact h01'
        · change (qEff flip (reindexFrame S2.F tauC tauC_aut) 8 : ℝ) ≤
            (qEff flip (reindexFrame S2.F tauC tauC_aut) 9 : ℝ)
          rw [qEff_reindex, qEff_reindex]
          have hc8 : autEdge 10 tauC 8 = 8 := by decide
          have hc9 : autEdge 10 tauC 9 = 9 := by decide
          rw [hc8, hc9]; exact h89
        · change (qEff flip (reindexFrame S2.F tauC tauC_aut) 2 : ℝ) ≤
            (qEff flip (reindexFrame S2.F tauC tauC_aut) 5 : ℝ)
          rw [qEff_reindex, qEff_reindex]
          have hc2' : autEdge 10 tauC 2 = 5 := by decide
          have hc5' : autEdge 10 tauC 5 = 2 := by decide
          rw [hc2', hc5']; exact h
    exact ElevenSWAR05.analytic_false S3 h01'' h89' h25
      (htips_auto 10 4 _ S3 hc3 _ _ _ (by decide))
  | 6 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 10 := Fin.ext hana.1.1
    have hc : code = 17 := hana.1.2
    have hm : m = ElevenSWAR06.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR06.analytic_false S (htips_auto 10 17 _ S hcode _ _ _ (by decide))
  | 7 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 11 := Fin.ext hana.1.1
    have hc : code = 35 := hana.1.2
    have hm : m = ElevenSWAR07.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR07.analytic_false S (htips_auto 11 35 _ S hcode _ _ _ (by decide))
  | 8 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 19 := Fin.ext hana.1.1
    have hc : code = 364 := hana.1.2
    have hm : m = ElevenSWAR08.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR08.analytic_false S (htips_auto 19 364 _ S hcode _ _ _ (by decide))
  | 9 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 19 := Fin.ext hana.1.1
    have hc : code = 364 := hana.1.2
    have hm : m = ElevenSWAR09.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR09.analytic_false S (htips_auto 19 364 _ S hcode _ _ _ (by decide))
  | 10 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 21 := Fin.ext hana.1.1
    have hc : code = 364 := hana.1.2
    have hm : m = ElevenSWAR10.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR10.analytic_false S (htips_auto 21 364 _ S hcode _ _ _ (by decide))
  | 11 =>
    simp only [isAnalytic, Bool.and_eq_true, beq_iff_eq] at hana
    have hg : g = 21 := Fin.ext hana.1.1
    have hc : code = 364 := hana.1.2
    have hm : m = ElevenSWAR11.mVec := hmk_m hana.2
    subst hg; subst hc; subst hm
    exact ElevenSWAR11.analytic_false S (htips_auto 21 364 _ S hcode _ _ _ (by decide))
  | k + 12 =>
    simp [isAnalytic] at hana

/-! ## 5. Main Graph Refutation Theorem (Called Once per Graph `G00..G21`) -/

theorem refute_graph {p : Bias} {t : Tab} {w j : ℝ}
    (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0 : ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j) < value 7)
    (g : Fin 22) (F : Frame11 p g)
    (auts : List (Fin 7 → Fin 7)) (hauts : auts.all (isAut g) = true)
    (entries : List CodeCertEntry) (hent : entries.all (checkEntry g) = true)
    (hcov : ∀ code, validCode g code = true →
      ∃ σ ∈ auts, ∃ flip : Bool,
        (codeBitset (entries.map (·.code))).testBit (applyAutCode g σ flip code) = true) :
    False := by
  set code0 := actualCode p t F
  have hval : validCode g code0 = true := validCode_actual ht hj he hv F
  obtain ⟨σ, hσ_mem, flip, hbit_flip⟩ := hcov code0 hval
  have hσ : isAut g σ = true := List.all_eq_true.mp hauts σ hσ_mem
  have hmem_code : applyAutCode g σ flip code0 ∈ entries.map (·.code) :=
    mem_of_codeBitset hbit_flip
  obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_map.mp hmem_code
  set F' := reindexFrame F σ hσ
  have hcode' (e : Fin 11) : edgeLab ent.code e = flipLab flip (actualLab p t F' e) := by
    rw [hent_eq, edgeLab_applyAutCode, edgeLab_actualCode]
    have ha : actualLab p t F' e = actualLab p t F (autEdge g σ e) := by
      unfold actualLab; rw [edgeAxis_reindex]
    rw [ha]
  obtain ⟨m', S', hm'_mem, hSF'⟩ := buildSpec ht hj he hv F' flip ent.code hcode'
  have hent_ok : checkEntry g ent = true := List.all_eq_true.mp hent ent hent_mem
  obtain ⟨id, hana⟩ := checkEntry_sound S' hm'_mem hent_ok
  exact kill_analytic ht hj he hv S' (hSF' ▸ hcode') hana

end

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ElevenFreeBridge
