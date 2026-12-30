import TenShape
import TenSevenMask
import FreeOptions

/-! Complete elimination of the unique 10-edge no-leaf graph (`2223344`),
combining `TenShape.unique_frame`, `remaining_tip`, `HardTips` (`Opposition.third`),
`FreeOptions.selected`, `Decodes.isolated`, and the 18 verified 7-player wire/merge
certificates in `TenSevenMask`. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity Wire Channel
open Bundles.Masks (Idx read)
open Bundles.Profile (key)
noncomputable section

private def k2 (a b : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * 0)

private def k3 (a b c : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * 0))

private def k4 (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * ((if c then 1 else 0) + 2 * ((if d then 1 else 0) + 2 * 0)))

private lemma key2_eq (f : Fin 2 → Bool) : key f = k2 (f 0) (f 1) := by simp [key, k2]
private lemma key3_eq (f : Fin 3 → Bool) : key f = k3 (f 0) (f 1) (f 2) := by simp [key, k3]
private lemma key4_eq (f : Fin 4 → Bool) : key f = k4 (f 0) (f 1) (f 2) (f 3) := by simp [key, k4]

private lemma not_both_forces {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    {u : Player} {d e : Axis} (hd : d ∈ ports p u) (he : e ∈ ports p u) (hne : d ≠ e)
    (hfT : Forces t p d true) (hfF : Forces t p d false) : False := by
  have hdec : Decodes t p d := fun b => by cases b; exact hfF; exact hfT
  have hiso := hdec.isolated ht
  exact Finset.disjoint_left.mp (hiso.2 e (Finset.mem_filter.mp he).1 hne)
    (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp he).2

private lemma forces_unique {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    {u : Player} {d e : Axis} (hd : d ∈ ports p u) (he : e ∈ ports p u) (hne : d ≠ e)
    {c1 c2 : Bool} (hf1 : Forces t p d c1) (hf2 : Forces t p d c2) : c1 = c2 := by
  cases c1 <;> cases c2
  · rfl
  · exact (not_both_forces ht hd he hne hf2 hf1).elim
  · exact (not_both_forces ht hd he hne hf1 hf2).elim
  · rfl

private lemma tip_row_ok {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    {u : Player} {d0 d1 : Axis} {col : Bool}
    (hports : ports p u = {d0, d1})
    (hf0 : Forces t p d0 col) (hf1 : Forces t p d1 col) :
    (∀ x, Wins t p true x → (tipPair col).1.testBit (k2 (x d0) (x d1)) = true) ∧
    (∀ x, Wins t p false x → (tipPair col).2.testBit (k2 (x d0) (x d1)) = false) := by
  constructor
  · intro x hx
    cases col
    · obtain ⟨y, hy⟩ := ht.winning false
      obtain ⟨d, hd, hxd, _⟩ := hit_colour ht u hx hy
      rw [hports, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · cases x d1 <;> simp [tipPair, k2, hxd] <;> decide
      · cases x d0 <;> simp [tipPair, k2, hxd] <;> decide
    · have h0 := hf0 x hx; have h1 := hf1 x hx
      simp [tipPair, k2, h0, h1]; try decide
  · intro y hy
    cases col
    · have h0 := hf0 y hy; have h1 := hf1 y hy
      simp [tipPair, k2, h0, h1]; try decide
    · obtain ⟨x, hx⟩ := ht.winning true
      obtain ⟨d, hd, _, hyd⟩ := hit_colour ht u hx hy
      rw [hports, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · cases y d1 <;> (simp [tipPair, k2, hyd]; try decide)
      · cases y d0 <;> (simp [tipPair, k2, hyd]; try decide)

private lemma freeBook2_tf : freeBook 2 true false = [14] := by decide
private lemma freeBook2_ft : freeBook 2 false true = [8] := by decide
private lemma freeBook2_tt : freeBook 2 true true = [8, 14] := by decide

private lemma deg3_bool_H (col b0 b1 b2 : Bool)
    (h1 : col = true → b0 = true)
    (h2 : (col = false ∧ b0 = true) ∨ (if col then (14 : ℕ) else 8).testBit (k2 b1 b2) = true) :
    (deg3Pair col).1.testBit (k3 b0 b1 b2) = true := by
  revert h1 h2; cases col <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma deg3_bool_T (col b0 b1 b2 : Bool)
    (h1 : col = false → b0 = false)
    (h2 : (col = true ∧ b0 = false) ∨ (if col then (14 : ℕ) else 8).testBit (k2 b1 b2) = false) :
    (deg3Pair col).2.testBit (k3 b0 b1 b2) = false := by
  revert h1 h2; cases col <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma deg3_row_ok {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    {u : Player} {d0 d1 d2 : Axis} {col : Bool}
    (hports : ports p u = {d0, d1, d2})
    (h01 : d0 ≠ d1) (h12 : d1 ≠ d2)
    (hf0 : Forces t p d0 col) (hfr1 : Free p t d1) (hfr2 : Free p t d2) :
    (∀ x, Wins t p true x → (deg3Pair col).1.testBit (k3 (x d0) (x d1) (x d2)) = true) ∧
    (∀ x, Wins t p false x → (deg3Pair col).2.testBit (k3 (x d0) (x d1) (x d2)) = false) := by
  have hd0_mem : d0 ∈ ports p u := by rw [hports]; simp
  have hd1_mem : d1 ∈ ports p u := by rw [hports]; simp
  have hd2_mem : d2 ∈ ports p u := by rw [hports]; simp
  let L : FreeList p t u 2 :=
    { v := ![d1, d2]
      inj := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [h12, h12.symm] at hij ⊢
      mem := fun j => by fin_cases j; exact ⟨hd1_mem, hfr1⟩; exact ⟨hd2_mem, hfr2⟩
      complete := fun d hd hfd => by
        rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact (hfd.2 col hf0).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩ }
  have hfp (c : Bool) : forcePresent p t u c = (col == c) := by
    apply Bool.eq_iff_iff.mpr
    rw [force_iff, beq_iff_eq]
    constructor
    · rintro ⟨d, hd, hfc⟩
      rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact forces_unique ht hd0_mem hd1_mem h01 hf0 hfc
      · exact (hfr1.2 c hfc).elim
      · exact (hfr2.2 c hfc).elim
    · rintro rfl; exact ⟨d0, hd0_mem, hf0⟩
  have hfpT : forcePresent p t u true = col := by rw [hfp]; cases col <;> rfl
  have hfpF : forcePresent p t u false = !col := by rw [hfp]; cases col <;> rfl
  obtain ⟨m, hm_mem, hm_eq⟩ := L.selected ht (.inl rfl)
  rw [hfpT, hfpF] at hm_mem
  have hm_val : m = if col then 14 else 8 := by
    cases col
    · rw [Bool.not_false, freeBook2_ft] at hm_mem; simpa using hm_mem
    · rw [Bool.not_true, freeBook2_tf] at hm_mem; simpa using hm_mem
  have hcore (x : Roll) : coreGate p t u x = (if col then (14 : ℕ) else 8).testBit (k2 (x d1) (x d2)) := by
    rw [← hm_eq x, hm_val, key2_eq]; rfl
  constructor
  · intro x hx
    obtain ⟨hfor, htr⟩ := passes ht hx u
    apply deg3_bool_H col (x d0) (x d1) (x d2)
    · intro hcol; exact hfor d0 hd0_mem (hcol ▸ hf0)
    · rcases htr with ⟨d, hd, hff, hxd⟩ | hc
      · rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact .inl ⟨forces_unique ht hd0_mem hd1_mem h01 hf0 hff, hxd⟩
        · exact (hfr1.2 false hff).elim
        · exact (hfr2.2 false hff).elim
      · exact .inr (by rwa [← hcore x])
  · intro x hx
    obtain ⟨hfor, htr⟩ := passes ht hx u
    apply deg3_bool_T col (x d0) (x d1) (x d2)
    · intro hcol; exact hfor d0 hd0_mem (hcol ▸ hf0)
    · rcases htr with ⟨d, hd, hft, hxd⟩ | hc
      · rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact .inl ⟨forces_unique ht hd0_mem hd1_mem h01 hf0 hft, hxd⟩
        · exact (hfr1.2 true hft).elim
        · exact (hfr2.2 true hft).elim
      · exact .inr (by rwa [← hcore x])

private lemma deg4_bool_H (c1 c2 g b0 b1 b2 b3 : Bool)
    (h1 : c1 = true → b0 = true) (h2 : c2 = true → b1 = true)
    (h3 : (c1 = false ∧ b0 = true) ∨ (c2 = false ∧ b1 = true) ∨
      (if c1 = c2 then (if c1 then (14 : ℕ) else 8) else (if g then 14 else 8)).testBit (k2 b2 b3) = true) :
    (deg4Pair c1 c2 g).1.testBit (k4 b0 b1 b2 b3) = true := by
  revert h1 h2 h3; cases c1 <;> cases c2 <;> cases g <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma deg4_bool_T (c1 c2 g b0 b1 b2 b3 : Bool)
    (h1 : c1 = false → b0 = false) (h2 : c2 = false → b1 = false)
    (h3 : (c1 = true ∧ b0 = false) ∨ (c2 = true ∧ b1 = false) ∨
      (if c1 = c2 then (if c1 then (14 : ℕ) else 8) else (if g then 14 else 8)).testBit (k2 b2 b3) = false) :
    (deg4Pair c1 c2 g).2.testBit (k4 b0 b1 b2 b3) = false := by
  revert h1 h2 h3; cases c1 <;> cases c2 <;> cases g <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma deg4_row_ok {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    {u : Player} {d0 d1 d2 d3 : Axis} {c1 c2 : Bool}
    (hports : ports p u = {d0, d1, d2, d3})
    (h02 : d0 ≠ d2) (h12 : d1 ≠ d2) (h23 : d2 ≠ d3)
    (hf0 : Forces t p d0 c1) (hf1 : Forces t p d1 c2) (hfr2 : Free p t d2) (hfr3 : Free p t d3) :
    ∃ g : Bool,
      (∀ x, Wins t p true x → (deg4Pair c1 c2 g).1.testBit (k4 (x d0) (x d1) (x d2) (x d3)) = true) ∧
      (∀ x, Wins t p false x → (deg4Pair c1 c2 g).2.testBit (k4 (x d0) (x d1) (x d2) (x d3)) = false) := by
  have hd0_mem : d0 ∈ ports p u := by rw [hports]; simp
  have hd1_mem : d1 ∈ ports p u := by rw [hports]; simp
  have hd2_mem : d2 ∈ ports p u := by rw [hports]; simp
  have hd3_mem : d3 ∈ ports p u := by rw [hports]; simp
  let L : FreeList p t u 2 :=
    { v := ![d2, d3]
      inj := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [h23, h23.symm] at hij ⊢
      mem := fun j => by fin_cases j; exact ⟨hd2_mem, hfr2⟩; exact ⟨hd3_mem, hfr3⟩
      complete := fun d hd hfd => by
        rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact (hfd.2 c1 hf0).elim
        · exact (hfd.2 c2 hf1).elim
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩ }
  have hfp (c : Bool) : forcePresent p t u c = ((c1 == c) || (c2 == c)) := by
    apply Bool.eq_iff_iff.mpr
    rw [force_iff, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    constructor
    · rintro ⟨d, hd, hfc⟩
      rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact .inl (forces_unique ht hd0_mem hd2_mem h02 hf0 hfc)
      · exact .inr (forces_unique ht hd1_mem hd2_mem h12 hf1 hfc)
      · exact (hfr2.2 c hfc).elim
      · exact (hfr3.2 c hfc).elim
    · rintro (rfl | rfl)
      · exact ⟨d0, hd0_mem, hf0⟩
      · exact ⟨d1, hd1_mem, hf1⟩
  have hfpT : forcePresent p t u true = (c1 || c2) := by rw [hfp]; cases c1 <;> cases c2 <;> rfl
  have hfpF : forcePresent p t u false = (!c1 || !c2) := by rw [hfp]; cases c1 <;> cases c2 <;> rfl
  obtain ⟨m, hm_mem, hm_eq⟩ := L.selected ht (.inl rfl)
  rw [hfpT, hfpF] at hm_mem
  obtain ⟨g, hm_val⟩ : ∃ g : Bool, m = if c1 = c2 then (if c1 then 14 else 8) else (if g then 14 else 8) := by
    cases c1 <;> cases c2
    · rw [Bool.or_false, Bool.not_false, Bool.or_true, freeBook2_ft] at hm_mem
      exact ⟨false, by simpa using hm_mem⟩
    · rw [Bool.false_or, Bool.not_false, Bool.true_or, freeBook2_tt] at hm_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rw [Bool.true_or, Bool.not_true, Bool.not_false, Bool.false_or, freeBook2_tt] at hm_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rw [Bool.true_or, Bool.not_true, Bool.or_false, freeBook2_tf] at hm_mem
      exact ⟨true, by simpa using hm_mem⟩
  have hcore (x : Roll) :
      coreGate p t u x = (if c1 = c2 then (if c1 then (14 : ℕ) else 8) else (if g then 14 else 8)).testBit (k2 (x d2) (x d3)) := by
    rw [← hm_eq x, hm_val, key2_eq]; rfl
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨hfor, htr⟩ := passes ht hx u
    apply deg4_bool_H c1 c2 g (x d0) (x d1) (x d2) (x d3)
    · intro hc1; exact hfor d0 hd0_mem (hc1 ▸ hf0)
    · intro hc2; exact hfor d1 hd1_mem (hc2 ▸ hf1)
    · rcases htr with ⟨d, hd, hff, hxd⟩ | hc
      · rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact .inl ⟨forces_unique ht hd0_mem hd2_mem h02 hf0 hff, hxd⟩
        · exact .inr (.inl ⟨forces_unique ht hd1_mem hd2_mem h12 hf1 hff, hxd⟩)
        · exact (hfr2.2 false hff).elim
        · exact (hfr3.2 false hff).elim
      · exact .inr (.inr (by rwa [← hcore x]))
  · intro x hx
    obtain ⟨hfor, htr⟩ := passes ht hx u
    apply deg4_bool_T c1 c2 g (x d0) (x d1) (x d2) (x d3)
    · intro hc1; exact hfor d0 hd0_mem (hc1 ▸ hf0)
    · intro hc2; exact hfor d1 hd1_mem (hc2 ▸ hf1)
    · rcases htr with ⟨d, hd, hft, hxd⟩ | hc
      · rw [hports, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact .inl ⟨forces_unique ht hd0_mem hd2_mem h02 hf0 hft, hxd⟩
        · exact .inr (.inl ⟨forces_unique ht hd1_mem hd2_mem h12 hf1 hft, hxd⟩)
        · exact (hfr2.2 true hft).elim
        · exact (hfr3.2 true hft).elim
      · exact .inr (.inr (by rwa [← hcore x]))

private lemma tip_of_ports {p : Bias} {k i j : Player}
    (hki : k ≠ i) (hkj : k ≠ j)
    (hp : ports p k = {spoke k i, spoke k j}) : Tip p k i j := by
  intro u hlink
  have hmem : spoke k u ∈ ports p k := Finset.mem_filter.mpr ⟨hlink.2, by simp [spoke, hlink.1]⟩
  rw [hp, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · have hval : (spoke k u).val = (spoke k i).val := congrArg Subtype.val h1
    simp only [spoke, dif_pos hlink.1, dif_pos hki] at hval
    have hu : u ∈ ({k, i} : Team) := by rw [← hval]; simp
    simp [hlink.1.symm] at hu; exact .inl hu
  · have hval : (spoke k u).val = (spoke k j).val := congrArg Subtype.val h2
    simp only [spoke, dif_pos hlink.1, dif_pos hkj] at hval
    have hu : u ∈ ({k, j} : Team) := by rw [← hval]; simp
    simp [hlink.1.symm] at hu; exact .inr hu

theorem ten_noleaf_impossible {p : Bias} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h10 : (live p).card = 10) (hs : short p = ∅) : False := by
  obtain ⟨x0, hx0, hroot⟩ := root_exists
  have hv := (seven_lower (exact_max hx0 hroot).1).lt_of_ne (fun h => hn (h ▸ exact_max hx0 hroot))
  have hcond := TenGraph.conditions ht hn h10 hs
  obtain ⟨F⟩ := hcond.unique_frame
  have hcolor := remaining_tip ht hx0 hroot hv
  have hhard := ht.hard_tips hx0 hroot hv
  -- Define the 3 tip triangles r0 (tip v0), r1 (tip v1), r2 (tip v2)
  have hne (i j : Fin 7) (hij : i ≠ j) : F.v i ≠ F.v j := F.v.injective.ne hij
  let r0 : Triangle := ⟨F.v 5, F.v 6, F.v 0, hne 5 6 (by decide), hne 6 0 (by decide), hne 0 5 (by decide)⟩
  let r1 : Triangle := ⟨F.v 6, F.v 3, F.v 1, hne 6 3 (by decide), hne 3 1 (by decide), hne 1 6 (by decide)⟩
  let r2 : Triangle := ⟨F.v 5, F.v 4, F.v 2, hne 5 4 (by decide), hne 4 2 (by decide), hne 2 5 (by decide)⟩
  have hr0_d : r0.d = F.e 0 := (F.e_eq 0).symm
  have hr0_f : r0.f = F.e 1 := by rw [F.e_eq 1]; exact spoke_symm (hne 0 6 (by decide))
  have hr0_e : r0.e = F.e 9 := (F.e_eq 9).symm
  have hr1_d : r1.d = F.e 3 := (F.e_eq 3).symm
  have hr1_f : r1.f = F.e 2 := by rw [F.e_eq 2]; exact spoke_symm (hne 1 3 (by decide))
  have hr1_e : r1.e = F.e 7 := by rw [F.e_eq 7]; exact spoke_symm (hne 3 6 (by decide))
  have hr2_d : r2.d = F.e 5 := (F.e_eq 5).symm
  have hr2_f : r2.f = F.e 4 := by rw [F.e_eq 4]; exact spoke_symm (hne 2 4 (by decide))
  have hr2_e : r2.e = F.e 8 := by rw [F.e_eq 8]; exact spoke_symm (hne 4 5 (by decide))
  have htip0 : Tip p r0.k r0.i r0.j :=
    tip_of_ports (hne 0 5 (by decide)) (hne 0 6 (by decide)) (by rw [F.ports0, F.e_eq 0, F.e_eq 1]; rfl)
  have htip1 : Tip p r1.k r1.i r1.j :=
    tip_of_ports (hne 1 6 (by decide)) (hne 1 3 (by decide))
      (by rw [F.ports1, F.e_eq 2, F.e_eq 3, Finset.pair_comm]; rfl)
  have htip2 : Tip p r2.k r2.i r2.j :=
    tip_of_ports (hne 2 5 (by decide)) (hne 2 4 (by decide))
      (by rw [F.ports2, F.e_eq 4, F.e_eq 5, Finset.pair_comm]; rfl)
  obtain ⟨hfr9, a, hfa0, hfa1⟩ := hcolor r0 htip0 (hr0_d ▸ F.live_e 0) (hr0_f ▸ F.live_e 1)
  obtain ⟨hfr7, b, hfb3, hfb2⟩ := hcolor r1 htip1 (hr1_d ▸ F.live_e 3) (hr1_f ▸ F.live_e 2)
  obtain ⟨hfr8, c, hfc5, hfc4⟩ := hcolor r2 htip2 (hr2_d ▸ F.live_e 5) (hr2_f ▸ F.live_e 4)
  rw [hr0_e] at hfr9; rw [hr0_d] at hfa0; rw [hr0_f] at hfa1
  rw [hr1_e] at hfr7; rw [hr1_d] at hfb3; rw [hr1_f] at hfb2
  rw [hr2_e] at hfr8; rw [hr2_d] at hfc5; rw [hr2_f] at hfc4
  -- Fourth free edge: F.e 6 = (v3, v4) via HardTips on r1 (deg v3 = 3)
  have hL1 : Live p t r1 b := ⟨htip1, hr1_d ▸ F.live_e 3, hr1_f ▸ F.live_e 2,
    hr1_e.symm ▸ hfr7, hr1_d.symm ▸ hfb3, hr1_f.symm ▸ hfb2⟩
  have hdeg3 : (ports p r1.j).card ≤ 3 := by
    change (ports p (F.v 3)).card ≤ 3
    rw [F.ports3]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  obtain ⟨d6, hd6_ne7, hd6_ne2, hd6_fr, hd6_ports⟩ := (hhard r1 b hL1).2.2.2.2 hdeg3
  have hfr6 : Free p t (F.e 6) := by
    have hmem : F.e 6 ∈ ({r1.e, r1.f, d6} : Batch) := by
      rw [← hd6_ports]; change F.e 6 ∈ ports p (F.v 3); rw [F.ports3]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hr1_e, hr1_f] at hmem
    rcases hmem with h67 | h62 | rfl
    · exact ((F.inj.ne (by decide : (6 : Idx) ≠ 7)) h67).elim
    · exact ((F.inj.ne (by decide : (6 : Idx) ≠ 2)) h62).elim
    · exact hd6_fr
  -- Row checks for all 7 vertices
  obtain ⟨h0H, h0T⟩ := tip_row_ok ht F.ports0 hfa0 hfa1
  obtain ⟨h1H, h1T⟩ := tip_row_ok ht F.ports1 hfb2 hfb3
  obtain ⟨h2H, h2T⟩ := tip_row_ok ht F.ports2 hfc4 hfc5
  obtain ⟨h3H, h3T⟩ := deg3_row_ok ht F.ports3 (F.inj.ne (by decide)) (F.inj.ne (by decide)) hfb2 hfr6 hfr7
  obtain ⟨h4H, h4T⟩ := deg3_row_ok ht F.ports4 (F.inj.ne (by decide)) (F.inj.ne (by decide)) hfc4 hfr6 hfr8
  obtain ⟨g5, h5H, h5T⟩ := deg4_row_ok ht F.ports5
    (F.inj.ne (by decide)) (F.inj.ne (by decide)) (F.inj.ne (by decide)) hfa0 hfc5 hfr8 hfr9
  obtain ⟨g6, h6H, h6T⟩ := deg4_row_ok ht F.ports6
    (F.inj.ne (by decide)) (F.inj.ne (by decide)) (F.inj.ne (by decide)) hfa1 hfb3 hfr7 hfr9
  -- Assemble the winning inclusion into `assemble7 (tenRows a b c g5 g6)`
  have hcover (s : Bool) (x : Roll) (hx : Wins t p s x) :
      read (assemble7 (tenRows a b c g5 g6) s) (x ∘ F.e) = true := by
    rw [assembly7]
    intro i
    fin_cases i
    · change (if s then (tipPair a).1 else (tipPair a).2).testBit (key (fun k : Fin 2 => x (F.e (tenPos 0 k)))) = s
      rw [key2_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases s; exact h0T x hx; exact h0H x hx
    · change (if s then (tipPair b).1 else (tipPair b).2).testBit (key (fun k : Fin 2 => x (F.e (tenPos 1 k)))) = s
      rw [key2_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases s; exact h1T x hx; exact h1H x hx
    · change (if s then (tipPair c).1 else (tipPair c).2).testBit (key (fun k : Fin 2 => x (F.e (tenPos 2 k)))) = s
      rw [key2_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases s; exact h2T x hx; exact h2H x hx
    · change (if s then (deg3Pair b).1 else (deg3Pair b).2).testBit (key (fun k : Fin 3 => x (F.e (tenPos 3 k)))) = s
      rw [key3_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases s; exact h3T x hx; exact h3H x hx
    · change (if s then (deg3Pair c).1 else (deg3Pair c).2).testBit (key (fun k : Fin 3 => x (F.e (tenPos 4 k)))) = s
      rw [key3_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases s; exact h4T x hx; exact h4H x hx
    · change (if s then (deg4Pair a c g5).1 else (deg4Pair a c g5).2).testBit (key (fun k : Fin 4 => x (F.e (tenPos 5 k)))) = s
      rw [key4_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases s; exact h5T x hx; exact h5H x hx
    · change (if s then (deg4Pair a b g6).1 else (deg4Pair a b g6).2).testBit (key (fun k : Fin 4 => x (F.e (tenPos 6 k)))) = s
      rw [key4_eq]; simp only [tenPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      cases s; exact h6T x hx; exact h6H x hx
  have hok := all_ten_cases_ok a b c g5 g6
  unfold tenCaseOk at hok
  rcases hcert : tenCert a b c g5 g6 with ⟨i, j, P⟩
  rw [hcert] at hok
  simp only [Bool.and_eq_true, bne_iff_ne] at hok
  exact ten_mask_impossible ht F.inj F.live_e hok.1.1 hok.1.2 hok.2 (hcover true) (hcover false)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
