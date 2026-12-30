import Q19258SWAR
import LastNine
import MaskReach

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx X nine q19258 read assemble assembly same option option_moves option_mono
  upward mono_of_upward Proof verify sound)
open Bundles.Profile (turn twist twist_avg rev probability)
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient (transportBias turn_twice)
noncomputable section

set_option exponentiation.threshold 1100

/-! ## 1. `S₃` symmetry of `q19258` -/

private def f01 : Idx → Idx
  | 0 => 1 | 1 => 0
  | 3 => 4 | 4 => 3
  | 7 => 8 | 8 => 7
  | i => i

private def f12 : Idx → Idx
  | 1 => 2 | 2 => 1
  | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6
  | i => i

private lemma f01_inv : ∀ i : Idx, f01 (f01 i) = i := by decide
private lemma f12_inv : ∀ i : Idx, f12 (f12 i) = i := by decide

private def swap01 : Equiv.Perm Idx := ⟨f01, f01, f01_inv, f01_inv⟩
private def swap12 : Equiv.Perm Idx := ⟨f12, f12, f12_inv, f12_inv⟩

private def k3' (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * 0))

private def k4' (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * ((if d then 1 else 0) + 2 * 0)))

private lemma key3_eq' (f : Fin 3 → Bool) : Bundles.Profile.key f = k3' (f 0) (f 1) (f 2) := by
  simp [Bundles.Profile.key, k3']

private lemma key4_eq' (f : Fin 4 → Bool) : Bundles.Profile.key f = k4' (f 0) (f 1) (f 2) (f 3) := by
  simp [Bundles.Profile.key, k4']

private lemma row128_01 (a b c : Bool) : (128 : ℕ).testBit (k3' b a c) = (128 : ℕ).testBit (k3' a b c) := by
  cases a <;> cases b <;> cases c <;> decide
private lemma row128_12 (a b c : Bool) : (128 : ℕ).testBit (k3' a c b) = (128 : ℕ).testBit (k3' a b c) := by
  cases a <;> cases b <;> cases c <;> decide
private lemma row232_01 (a b c : Bool) : (232 : ℕ).testBit (k3' b a c) = (232 : ℕ).testBit (k3' a b c) := by
  cases a <;> cases b <;> cases c <;> decide
private lemma row232_12 (a b c : Bool) : (232 : ℕ).testBit (k3' a c b) = (232 : ℕ).testBit (k3' a b c) := by
  cases a <;> cases b <;> cases c <;> decide
private lemma row43136_23 (a b c d : Bool) : (43136 : ℕ).testBit (k4' a b d c) = (43136 : ℕ).testBit (k4' a b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma read_q19258_swap01 (b : Bool) (x : X) :
    read (assemble nine q19258.rows b) (twist swap01 false x) =
    read (assemble nine q19258.rows b) x := by
  apply Bool.eq_iff_iff.mpr
  rw [assembly, assembly]
  have htw (j : Idx) : twist swap01 false x j = x (f01 j) := rfl
  have hr0 : (if b then (q19258.rows 0).1 else (q19258.rows 0).2) = 128 := by cases b <;> rfl
  have hr1 : (if b then (q19258.rows 1).1 else (q19258.rows 1).2) = 232 := by cases b <;> rfl
  have hr2 : (if b then (q19258.rows 2).1 else (q19258.rows 2).2) = 43136 := by cases b <;> rfl
  have hr3 : (if b then (q19258.rows 3).1 else (q19258.rows 3).2) = 43136 := by cases b <;> rfl
  have hr4 : (if b then (q19258.rows 4).1 else (q19258.rows 4).2) = 43136 := by cases b <;> rfl
  have ha0 : Bundles.Profile.key (twist swap01 false x ∘ nine.pos 0) = k3' (x 1) (x 0) (x 2) := by
    change Bundles.Profile.key (fun k : Fin 3 => twist swap01 false x (nine.pos 0 k)) = _
    rw [key3_eq']; simp [nine, htw, f01]
  have hb0 : Bundles.Profile.key (x ∘ nine.pos 0) = k3' (x 0) (x 1) (x 2) := by
    change Bundles.Profile.key (fun k : Fin 3 => x (nine.pos 0 k)) = _
    rw [key3_eq']; simp [nine]
  have ha1 : Bundles.Profile.key (twist swap01 false x ∘ nine.pos 1) = k3' (x 4) (x 3) (x 5) := by
    change Bundles.Profile.key (fun k : Fin 3 => twist swap01 false x (nine.pos 1 k)) = _
    rw [key3_eq']; simp [nine, htw, f01]
  have hb1 : Bundles.Profile.key (x ∘ nine.pos 1) = k3' (x 3) (x 4) (x 5) := by
    change Bundles.Profile.key (fun k : Fin 3 => x (nine.pos 1 k)) = _
    rw [key3_eq']; simp [nine]
  have ha2 : Bundles.Profile.key (twist swap01 false x ∘ nine.pos 2) = k4' (x 1) (x 4) (x 6) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap01 false x (nine.pos 2 k)) = _
    rw [key4_eq']; simp [nine, htw, f01]
  have hb2 : Bundles.Profile.key (x ∘ nine.pos 2) = k4' (x 0) (x 3) (x 6) (x 7) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 2 k)) = _
    rw [key4_eq']; simp [nine]
  have ha3 : Bundles.Profile.key (twist swap01 false x ∘ nine.pos 3) = k4' (x 0) (x 3) (x 6) (x 7) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap01 false x (nine.pos 3 k)) = _
    rw [key4_eq']; simp [nine, htw, f01]
  have hb3 : Bundles.Profile.key (x ∘ nine.pos 3) = k4' (x 1) (x 4) (x 6) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 3 k)) = _
    rw [key4_eq']; simp [nine]
  have ha4 : Bundles.Profile.key (twist swap01 false x ∘ nine.pos 4) = k4' (x 2) (x 5) (x 8) (x 7) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap01 false x (nine.pos 4 k)) = _
    rw [key4_eq']; simp [nine, htw, f01]
  have hb4 : Bundles.Profile.key (x ∘ nine.pos 4) = k4' (x 2) (x 5) (x 7) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 4 k)) = _
    rw [key4_eq']; simp [nine]
  constructor <;> intro h i <;> fin_cases i
  · simpa [hr0, ha0, hb0, row128_01] using h 0
  · simpa [hr1, ha1, hb1, row232_01] using h 1
  · simpa [hr2, hr3, ha3, hb2] using h 3
  · simpa [hr3, hr2, ha2, hb3] using h 2
  · simpa [hr4, ha4, hb4, row43136_23] using h 4
  · simpa [hr0, ha0, hb0, row128_01] using h 0
  · simpa [hr1, ha1, hb1, row232_01] using h 1
  · simpa [hr2, hr3, ha2, hb3] using h 3
  · simpa [hr3, hr2, ha3, hb2] using h 2
  · simpa [hr4, ha4, hb4, row43136_23] using h 4

private lemma read_q19258_swap12 (b : Bool) (x : X) :
    read (assemble nine q19258.rows b) (twist swap12 false x) =
    read (assemble nine q19258.rows b) x := by
  apply Bool.eq_iff_iff.mpr
  rw [assembly, assembly]
  have htw (j : Idx) : twist swap12 false x j = x (f12 j) := rfl
  have hr0 : (if b then (q19258.rows 0).1 else (q19258.rows 0).2) = 128 := by cases b <;> rfl
  have hr1 : (if b then (q19258.rows 1).1 else (q19258.rows 1).2) = 232 := by cases b <;> rfl
  have hr2 : (if b then (q19258.rows 2).1 else (q19258.rows 2).2) = 43136 := by cases b <;> rfl
  have hr3 : (if b then (q19258.rows 3).1 else (q19258.rows 3).2) = 43136 := by cases b <;> rfl
  have hr4 : (if b then (q19258.rows 4).1 else (q19258.rows 4).2) = 43136 := by cases b <;> rfl
  have ha0 : Bundles.Profile.key (twist swap12 false x ∘ nine.pos 0) = k3' (x 0) (x 2) (x 1) := by
    change Bundles.Profile.key (fun k : Fin 3 => twist swap12 false x (nine.pos 0 k)) = _
    rw [key3_eq']; simp [nine, htw, f12]
  have hb0 : Bundles.Profile.key (x ∘ nine.pos 0) = k3' (x 0) (x 1) (x 2) := by
    change Bundles.Profile.key (fun k : Fin 3 => x (nine.pos 0 k)) = _
    rw [key3_eq']; simp [nine]
  have ha1 : Bundles.Profile.key (twist swap12 false x ∘ nine.pos 1) = k3' (x 3) (x 5) (x 4) := by
    change Bundles.Profile.key (fun k : Fin 3 => twist swap12 false x (nine.pos 1 k)) = _
    rw [key3_eq']; simp [nine, htw, f12]
  have hb1 : Bundles.Profile.key (x ∘ nine.pos 1) = k3' (x 3) (x 4) (x 5) := by
    change Bundles.Profile.key (fun k : Fin 3 => x (nine.pos 1 k)) = _
    rw [key3_eq']; simp [nine]
  have ha2 : Bundles.Profile.key (twist swap12 false x ∘ nine.pos 2) = k4' (x 0) (x 3) (x 7) (x 6) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap12 false x (nine.pos 2 k)) = _
    rw [key4_eq']; simp [nine, htw, f12]
  have hb2 : Bundles.Profile.key (x ∘ nine.pos 2) = k4' (x 0) (x 3) (x 6) (x 7) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 2 k)) = _
    rw [key4_eq']; simp [nine]
  have ha3 : Bundles.Profile.key (twist swap12 false x ∘ nine.pos 3) = k4' (x 2) (x 5) (x 7) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap12 false x (nine.pos 3 k)) = _
    rw [key4_eq']; simp [nine, htw, f12]
  have hb3 : Bundles.Profile.key (x ∘ nine.pos 3) = k4' (x 1) (x 4) (x 6) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 3 k)) = _
    rw [key4_eq']; simp [nine]
  have ha4 : Bundles.Profile.key (twist swap12 false x ∘ nine.pos 4) = k4' (x 1) (x 4) (x 6) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => twist swap12 false x (nine.pos 4 k)) = _
    rw [key4_eq']; simp [nine, htw, f12]
  have hb4 : Bundles.Profile.key (x ∘ nine.pos 4) = k4' (x 2) (x 5) (x 7) (x 8) := by
    change Bundles.Profile.key (fun k : Fin 4 => x (nine.pos 4 k)) = _
    rw [key4_eq']; simp [nine]
  constructor <;> intro h i <;> fin_cases i
  · simpa [hr0, ha0, hb0, row128_12] using h 0
  · simpa [hr1, ha1, hb1, row232_12] using h 1
  · simpa [hr2, ha2, hb2, row43136_23] using h 2
  · simpa [hr3, hr4, ha4, hb3] using h 4
  · simpa [hr4, hr3, ha3, hb4] using h 3
  · simpa [hr0, ha0, hb0, row128_12] using h 0
  · simpa [hr1, ha1, hb1, row232_12] using h 1
  · simpa [hr2, ha2, hb2, row43136_23] using h 2
  · simpa [hr3, hr4, ha3, hb4] using h 4
  · simpa [hr4, hr3, ha4, hb3] using h 3

private lemma rev_false_eq (a : I) : rev false a = a := by
  ext; simp [rev, Bundles.Box.orient]

private lemma avg_q19258_swap01 (q : Bundles.Bias Idx) (b : Bool) :
    Bundles.avg (fun i => q (swap01 i)) (Bundles.ind ∘ read (assemble nine q19258.rows b)) =
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows b)) := by
  have h1 : (fun i => q (swap01 i)) = (fun i => rev false (q (swap01 i))) := by
    funext i; exact (rev_false_eq _).symm
  rw [h1, ← twist_avg]
  apply congrArg (Bundles.avg q)
  funext x
  simp only [Function.comp_apply, read_q19258_swap01]

private lemma avg_q19258_swap12 (q : Bundles.Bias Idx) (b : Bool) :
    Bundles.avg (fun i => q (swap12 i)) (Bundles.ind ∘ read (assemble nine q19258.rows b)) =
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows b)) := by
  have h1 : (fun i => q (swap12 i)) = (fun i => rev false (q (swap12 i))) := by
    funext i; exact (rev_false_eq _).symm
  rw [h1, ← twist_avg]
  apply congrArg (Bundles.avg q)
  funext x
  simp only [Function.comp_apply, read_q19258_swap12]

private lemma q19258_step1 (q : Bundles.Bias Idx)
    (_h81 : (q 8 : ℝ) ≤ q 1) (h82 : (q 8 : ℝ) ≤ q 2)
    (_h70 : (q 7 : ℝ) ≤ q 0) (h72 : (q 7 : ℝ) ≤ q 2)
    (h60 : (q 6 : ℝ) ≤ q 0) (h61 : (q 6 : ℝ) ≤ q 1)
    (h02 : (q 2 : ℝ) ≤ q 0) (h12 : (q 2 : ℝ) ≤ q 1) :
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows true)) *
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows false)) ≤ 967 / 50000 := by
  rcases le_total (q 1 : ℝ) (q 0 : ℝ) with h01 | h10
  · exact Bundles.Masks.Q19258SWAR.q19258_sorted_prod q h01 h12 h82 h72 h61
  · let q' : Bundles.Bias Idx := fun i => q (swap01 i)
    rw [← avg_q19258_swap01 q true, ← avg_q19258_swap01 q false]
    exact Bundles.Masks.Q19258SWAR.q19258_sorted_prod q' h10 h02 h72 h82 h60

theorem q19258_unsorted_prod (q : Bundles.Bias Idx)
    (h81 : (q 8 : ℝ) ≤ q 1) (h82 : (q 8 : ℝ) ≤ q 2)
    (h70 : (q 7 : ℝ) ≤ q 0) (h72 : (q 7 : ℝ) ≤ q 2)
    (h60 : (q 6 : ℝ) ≤ q 0) (h61 : (q 6 : ℝ) ≤ q 1) :
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows true)) *
    Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows false)) ≤ 967 / 50000 := by
  rcases le_total (q 1 : ℝ) (q 0 : ℝ) with h01 | h10
  · rcases le_total (q 2 : ℝ) (q 1 : ℝ) with h12 | h21
    · exact q19258_step1 q h81 h82 h70 h72 h60 h61 (h12.trans h01) h12
    · let q' : Bundles.Bias Idx := fun i => q (swap12 i)
      rw [← avg_q19258_swap12 q true, ← avg_q19258_swap12 q false]
      exact q19258_step1 q' h82 h81 h60 h61 h70 h72 h01 h21
  · let q1 : Bundles.Bias Idx := fun i => q (swap01 i)
    rw [← avg_q19258_swap01 q true, ← avg_q19258_swap01 q false]
    rcases le_total (q1 2 : ℝ) (q1 1 : ℝ) with h12 | h21
    · exact q19258_step1 q1 h70 h72 h81 h82 h61 h60 (h12.trans h10) h12
    · let q2 : Bundles.Bias Idx := fun i => q1 (swap12 i)
      rw [← avg_q19258_swap12 q1 true, ← avg_q19258_swap12 q1 false]
      exact q19258_step1 q2 h72 h70 h61 h60 h81 h82 h10 h21

/-! ## 2. Six one-leaf wire certificates and bias-order extraction -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private lemma six_wires_ok :
    let H := assemble nine q19258.rows true
    let T := assemble nine q19258.rows false
    (upward H &&
    verify (.wire 65 7 56 56 70) (option 8 1 false (same 6 7 H)) (option 8 1 true (same 6 7 T)) &&
    verify (.wire 65 7 56 56 70) (option 8 2 false (same 6 7 H)) (option 8 2 true (same 6 7 T)) &&
    verify (.wire 66 7 56 56 69) (option 7 0 false (same 6 8 H)) (option 7 0 true (same 6 8 T)) &&
    verify (.wire 66 7 56 56 69) (option 7 2 false (same 6 8 H)) (option 7 2 true (same 6 8 T)) &&
    verify (.wire 132 7 56 56 131) (option 6 0 false (same 7 8 H)) (option 6 0 true (same 7 8 T)) &&
    verify (.wire 132 7 56 56 131) (option 6 1 false (same 7 8 H)) (option 6 1 true (same 7 8 T)))
    = true := by decide

private lemma wire_order {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    {D : Frame p r nine} {c : Bool} {σ : Equiv.Perm Idx} {b : Bool}
    (hσ : ∀ j, nine.live j = true → nine.live (σ j) = true)
    (hm : ∀ s x, Wins t p s x →
      read (assemble nine q19258.rows (turn b (turn c s)))
        (twist σ b ((invert c x) ∘ D.e)) = true)
    {i j u l : Idx} {fH fT : Bool} {cert : Proof}
    (hi : nine.live i = true) (hj : nine.live j = true) (hne : i ≠ j)
    (hui : u ≠ i) (hli : l ≠ i)
    (hup : upward (assemble nine q19258.rows true) = true)
    (hok : verify cert
      (option u l fH (same i j (assemble nine q19258.rows true)))
      (option u l fT (same i j (assemble nine q19258.rows false))) = true) :
    let q := transportBias σ b (transportBias (Equiv.refl Idx) c (p ∘ D.e))
    (q u : ℝ) < (q l : ℝ) := by
  intro q
  by_contra hnot
  push Not at hnot
  let di := D.e (σ i)
  let dj := D.e (σ j)
  have hdi : di ∈ live p := D.liveAt (σ i) (hσ i hi)
  have hdj : dj ∈ live p := D.liveAt (σ j) (hσ j hj)
  have hdne : di ≠ dj := D.inj.ne (σ.injective.ne hne)
  obtain ⟨a0, hb⟩ := Sync.both ht hdi hdj hdne
  let p1 : Bias := Function.update p di a0
  let q1 : Bundles.Bias Idx := transportBias σ b (transportBias (Equiv.refl Idx) c (p1 ∘ D.e))
  let a : I := rev b (rev c (p r))
  have hq1_eq (k : Idx) (hk : k ≠ i) : q1 k = q k := by
    have hne' : D.e (σ k) ≠ di := D.inj.ne (σ.injective.ne hk)
    simp only [q1, q, transportBias, Function.comp_apply, Equiv.refl_apply, p1, Function.update_of_ne hne']
  have hlu1 : (q1 l : ℝ) ≤ (q1 u : ℝ) := by rw [hq1_eq l hli, hq1_eq u hui]; exact hnot
  let G : Bool → Bundles.Kernel Idx := fun s z =>
    (Bundles.ind ∘ read (same i j (assemble nine q19258.rows (turn b (turn c s)))))
      (twist σ b (twist (Equiv.refl Idx) c z))
  have hcomm (z : Roll) :
      Bundles.Ordered.equal i j (twist σ b (twist (Equiv.refl Idx) c (Sync.join di dj z ∘ D.e))) =
      Bundles.Ordered.equal i j (twist σ b (twist (Equiv.refl Idx) c (z ∘ D.e))) := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp only [Bundles.Ordered.equal, twist, Equiv.coe_fn_mk, Function.update_self, Function.comp_apply, Equiv.refl_apply, Sync.join]; rw [Function.update_of_ne hdne]
    · have hne' : D.e (σ k) ≠ dj := D.inj.ne (σ.injective.ne hk)
      simp [Bundles.Ordered.equal, hk, twist, Sync.join, hne']
  have hu : ∀ s z, G s (Sync.join di dj z ∘ D.e) = G s (z ∘ D.e) := by
    intro s z
    simp only [G, Function.comp_apply, Bundles.Masks.read_same, hcomm]
  have hproj : Sync.Project p t di dj D.e G := by
    constructor
    · intro s z
      unfold G Bundles.ind
      dsimp
      split <;> norm_num
    · intro s x hx hxeq
      have heq : Bundles.Ordered.equal i j (twist σ b (twist (Equiv.refl Idx) c (x ∘ D.e))) =
          twist σ b (twist (Equiv.refl Idx) c (x ∘ D.e)) := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp only [Bundles.Ordered.equal, twist, Equiv.coe_fn_mk, Function.update_self, Function.comp_apply, Equiv.refl_apply]; exact congrArg (fun v => turn b (turn c v)) hxeq
        · simp [Bundles.Ordered.equal, hk]
      have h1 := hm s x hx
      simp only [G, Function.comp_apply, Bundles.Masks.read_same, heq]
      change Bundles.ind (read (assemble nine q19258.rows (turn b (turn c s)))
        (twist σ b ((invert c x) ∘ D.e))) = 1
      rw [h1]; rfl
  have hcol (s : Bool) :
      value 7 < prob a (turn b (turn c s)) *
        Bundles.avg q1 (Bundles.ind ∘ read (same i j (assemble nine q19258.rows (turn b (turn c s))))) := by
    have hstep := (hb s).trans_le
      (column_after (decoded ht hr) (D.outside (σ j)).symm D.inj hu D.outside hproj hdne p1 s)
    have hpr : p1 r = p r := Function.update_of_ne (D.outside (σ i)).symm _ _
    have hprob : prob (p1 r) s = prob a (turn b (turn c s)) := by
      rw [hpr, show a = rev b (rev c (p r)) from rfl, probability, probability]
    have havg : Bundles.avg (p1 ∘ D.e) (G s) =
        Bundles.avg q1 (Bundles.ind ∘ read (same i j (assemble nine q19258.rows (turn b (turn c s))))) := by
      unfold G q1 transportBias
      change Bundles.avg (p1 ∘ D.e)
        ((Bundles.ind ∘ read (same i j (assemble nine q19258.rows (turn b (turn c s))))) ∘
          twist σ b ∘ twist (Equiv.refl Idx) c) = _
      rw [← Function.comp_assoc, twist_avg, twist_avg]
    rwa [hprob, havg] at hstep
  have hcol' (s' : Bool) :
      value 7 < prob a s' *
        Bundles.avg q1 (Bundles.ind ∘ read (same i j (assemble nine q19258.rows s'))) := by
    have h := hcol (turn c (turn b s'))
    rwa [turn_twice, turn_twice] at h
  have hmonoH : Monotone (read (option u l fH (same i j (assemble nine q19258.rows true)))) :=
    option_mono u l fH (by rw [Bundles.Masks.read_same]; exact (mono_of_upward hup).comp (Bundles.Ordered.same_mono _ _))
  have htree := Bundles.Masks.sound hok hmonoH
  obtain ⟨p', t', hrunH, hrunT⟩ := Bundles.Ordered.run htree q1
  have hleH : Bundles.avg q1 (Bundles.ind ∘ read (same i j (assemble nine q19258.rows true))) ≤
      SignedPair.col p' t' Finset.univ true :=
    (Bundles.moves_le hlu1 (option_moves u l fH _)).trans hrunH
  have hleT : Bundles.avg q1 (Bundles.ind ∘ read (same i j (assemble nine q19258.rows false))) ≤
      SignedPair.col p' t' Finset.univ false :=
    (Bundles.moves_le hlu1 (option_moves u l fT _)).trans hrunT
  obtain ⟨q', u', U, hU, _, hem⟩ := OddKernel.embed_to_n (by decide : 5 ≤ 7) p' t'
  have h2 (s' : Bool) : value 7 < prob a s' * SignedPair.col q' u' U s' := by
    rw [hem]
    cases s'
    · exact (hcol' false).trans_le (mul_le_mul_of_nonneg_left hleT (prob_nonneg _ _))
    · exact (hcol' true).trans_le (mul_le_mul_of_nonneg_left hleH (prob_nonneg _ _))
  obtain ⟨f, hf, h4, h5⟩ := SignedPair.realize q' u' a 1 (by omega : 7 = U.card + 2 * 1)
  have hg : value 7 < min (probAllHeads f) (probAllTails f) := by
    rw [h4, h5, pow_one, pow_one]
    exact lt_min (h2 true) (h2 false)
  exact hg.not_ge (le_csSup (payoffs_bounded 7) ⟨f, hf, rfl⟩)

/-! ## 3. Complete elimination of `q19258` -/

theorem q19258_impossible {p : Bias} {t : Tab} {w : ℝ} {r : Axis}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (hp : Pattern p t r nine q19258) : False := by
  obtain ⟨D, c, σ, b, hσ, hm⟩ := hp
  let P := transportBias (Equiv.refl Idx) c (p ∘ D.e)
  let q := transportBias σ b P
  let a := rev b (rev c (p r))
  have hw := six_wires_ok
  dsimp only at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨hup, hw81⟩, hw82⟩, hw70⟩, hw72⟩, hw60⟩, hw61⟩ := hw
  have h81 : (q 8 : ℝ) ≤ q 1 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw81).le
  have h82 : (q 8 : ℝ) ≤ q 2 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw82).le
  have h70 : (q 7 : ℝ) ≤ q 0 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw70).le
  have h72 : (q 7 : ℝ) ≤ q 2 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw72).le
  have h60 : (q 6 : ℝ) ≤ q 0 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw60).le
  have h61 : (q 6 : ℝ) ≤ q 1 := (wire_order ht hr hσ hm (by decide) (by decide) (by decide) (by decide) (by decide) hup hw61).le
  have hprod : Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows true)) *
      Bundles.avg q (Bundles.ind ∘ read (assemble nine q19258.rows false)) ≤ 967 / 50000 :=
    q19258_unsorted_prod q h81 h82 h70 h72 h60 h61
  -- Payoff lower bound for the exact same `(q, a)` (same proof as `OrbitPay.pay`)
  let F := fun s => Bundles.ind ∘ read (assemble nine q19258.rows s)
  have hdec := decoded ht hr
  have h0 (s : Bool) :
      winMass t s p ≤ prob a (turn b (turn c s)) * Bundles.avg q (F (turn b (turn c s))) := by
    let J := F (turn b (turn c s)) ∘ twist σ b ∘ twist (Equiv.refl Idx) c
    have hu : Bundles.Uses {r} (lamp r s) := by
      intro x y h; simp [lamp, h r (Finset.mem_singleton_self _)]
    have hv : Bundles.Uses (Finset.univ.image D.e) (fun x => J (x ∘ D.e)) := by
      intro x y h
      exact congrArg J (funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hd : Disjoint ({r} : Finset Axis) (Finset.univ.image D.e) := by
      apply Finset.disjoint_left.mpr; intro x hx hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact D.outside j (Finset.mem_singleton.mp hx)
    have he : Bundles.avg q (F (turn b (turn c s))) = Bundles.avg p (fun x => J (x ∘ D.e)) := by
      rw [Bundles.image_average D.e D.inj p J]
      unfold J; rw [← Function.comp_assoc, twist_avg, twist_avg]; rfl
    rw [he, show prob a (turn b (turn c s)) = prob (p r) s by
      rw [show a = rev b (rev c (p r)) from rfl, probability, probability], ← lamp_mass r s p]
    change Bundles.avg p _ ≤ Bundles.avg p (lamp r s) * _
    rw [← hu.indep hv hd]
    apply Bundles.bound
    · intro x; exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
    · intro x
      exact mul_nonneg (lamp_range _ _ _).1 (by
        change 0 ≤ Bundles.ind _; unfold Bundles.ind; split <;> norm_num)
    intro x hx hy
    have h1 := hm s x ⟨hx, hy⟩
    have h2 := hdec s x ⟨hx, hy⟩
    have h3 : J (x ∘ D.e) = 1 := if_pos h1
    simp [lamp, h2, h3]
  have hval (s' : Bool) : value 7 ≤ prob a s' * Bundles.avg q (F s') := by
    have hs := h0 (turn c (turn b s'))
    rw [turn_twice, turn_twice] at hs
    have hw : winMass t (turn c (turn b s')) p = value 7 := by
      cases turn c (turn b s')
      · exact ht.balancedT
      · exact ht.balancedH
    rwa [hw] at hs
  have hH : value 7 ≤ (a : ℝ) * Bundles.avg q (F true) := hval true
  have hT : value 7 ≤ (1 - (a : ℝ)) * Bundles.avg q (F false) := hval false
  have hVlo_pos : (0 : ℝ) < Vlo := by norm_num [Vlo]
  have hV_pos : 0 < value 7 := hVlo_pos.trans lower_numeric
  have hH_nn : 0 ≤ Bundles.avg q (F true) := by
    apply Finset.sum_nonneg; intro x _
    exact mul_nonneg (Bundles.mass_good q x) (by unfold F Bundles.ind; dsimp; split <;> norm_num)
  have hT_nn : 0 ≤ Bundles.avg q (F false) := by
    apply Finset.sum_nonneg; intro x _
    exact mul_nonneg (Bundles.mass_good q x) (by unfold F Bundles.ind; dsimp; split <;> norm_num)
  have ha_sq : (a : ℝ) * (1 - (a : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((a : ℝ) - 1 / 2)]
  have hsq : (value 7) ^ 2 ≤ ((a : ℝ) * (1 - (a : ℝ))) * (Bundles.avg q (F true) * Bundles.avg q (F false)) := by
    have hmul := mul_le_mul hH hT hV_pos.le (mul_nonneg a.property.1 hH_nn)
    linarith
  have hup_val : (value 7) ^ 2 ≤ (1 / 4 : ℝ) * (967 / 50000) := by
    have h1 : ((a : ℝ) * (1 - (a : ℝ))) * (Bundles.avg q (F true) * Bundles.avg q (F false)) ≤
        (1 / 4 : ℝ) * (Bundles.avg q (F true) * Bundles.avg q (F false)) :=
      mul_le_mul_of_nonneg_right ha_sq (mul_nonneg hH_nn hT_nn)
    have h2 : (1 / 4 : ℝ) * (Bundles.avg q (F true) * Bundles.avg q (F false)) ≤ (1 / 4 : ℝ) * (967 / 50000) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    exact hsq.trans (h1.trans h2)
  have hlo_val : (1 / 4 : ℝ) * (967 / 50000) < Vlo ^ 2 := by norm_num [Vlo]
  have hv_sq : Vlo ^ 2 < (value 7) ^ 2 := by nlinarith [lower_numeric, hVlo_pos]
  linarith

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
