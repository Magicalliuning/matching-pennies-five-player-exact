import EightEdgeWitData
import EightEdgeCerts
import EightEmbedding

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7

open Seven BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch LeafPeel
open CycleFive K3WGM SixEdge OddConnected SevenEdgeK3 SevenEdge5 EightEdgeK3 EightEdgeKron EightEdgeCerts EightEdgeWitData


noncomputable section

/-! ## 3. Elementary Classification of 7-Vertex 8-Edge Graphs (`G1..G5`) -/

def adjG1 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 6)) ∨ (i = 2 ∧ (j = 1 ∨ j = 5)) ∨
  (i = 3 ∧ (j = 0 ∨ j = 4)) ∨ (i = 4 ∧ (j = 0 ∨ j = 3)) ∨
  (i = 5 ∧ (j = 0 ∨ j = 2)) ∨ (i = 6 ∧ (j = 0 ∨ j = 1))

def adjG2 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 4 ∨ j = 5 ∨ j = 6)) ∨ (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 6)) ∨
  (i = 2 ∧ (j = 1 ∨ j = 5)) ∨ (i = 3 ∧ (j = 1 ∨ j = 4)) ∨
  (i = 4 ∧ (j = 0 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 2)) ∨
  (i = 6 ∧ (j = 0 ∨ j = 1))

def adjG3 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 2 ∨ j = 5 ∨ j = 6)) ∨ (i = 1 ∧ (j = 3 ∨ j = 4 ∨ j = 6)) ∨
  (i = 2 ∧ (j = 0 ∨ j = 5)) ∨ (i = 3 ∧ (j = 1 ∨ j = 4)) ∨
  (i = 4 ∧ (j = 1 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 2)) ∨
  (i = 6 ∧ (j = 0 ∨ j = 1))

def adjG4 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 5 ∨ j = 6)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4 ∨ j = 6)) ∨
  (i = 2 ∧ (j = 3 ∨ j = 5)) ∨ (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
  (i = 4 ∧ (j = 1 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 2)) ∨
  (i = 6 ∧ (j = 0 ∨ j = 1))

def adjG5 (i j : Fin 7) : Prop :=
  (i = 0 ∧ (j = 3 ∨ j = 5 ∨ j = 6)) ∨ (i = 1 ∧ (j = 4 ∨ j = 6)) ∨
  (i = 2 ∧ (j = 3 ∨ j = 5)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2 ∨ j = 4)) ∨
  (i = 4 ∧ (j = 1 ∨ j = 3)) ∨ (i = 5 ∧ (j = 0 ∨ j = 2)) ∨
  (i = 6 ∧ (j = 0 ∨ j = 1))

/-- Isomorphism of `p`'s live graph on `S` (`|S| = 7`) to a target adjacency predicate `target : Fin 7 → Fin 7 → Prop`. -/
def IsGraph7 {n : ℕ} (p : Die n → I) (S : Finset (Fin n)) (target : Fin 7 → Fin 7 → Prop) : Prop :=
  ∃ v : Fin 7 → Fin n, Function.Injective v ∧ S = Finset.univ.image v ∧
    ∀ i j : Fin 7, Adj p (v i) (v j) ↔ target i j

/-- Helper: build an injective `v : Fin 7 → α` from 7 pairwise distinct elements `x0..x6`. -/
def mk7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) : Fin 7 → α
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => x4 | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6

set_option maxHeartbeats 5000000 in
/-- **Elementary Classification of 7-vertex 8-edge surviving graphs**:
every connected 7-vertex 8-edge simple graph with `minDeg ≥ 2` and `StrictHallGe2`
(no independent set of size `≥ 2` with `|N(I)| ≤ |I|`) is isomorphic to `G1`, `G2`, `G3`, `G4`, or `G5`! -/
theorem seven_eq_eight_classify (q : Seven.Bias)
    (hcard : (live q).card = 8)
    (hdeg2 : ∀ x : Fin 7, 2 ≤ (adjSet q Finset.univ x).card)
    (hconn : ∀ T : Finset (Fin 7), T.Nonempty → T ≠ Finset.univ → ∃ x ∈ T, ∃ y ∉ T, Adj q x y)
    (hsh : ∀ Iset C : Finset (Fin 7), 2 ≤ Iset.card →
      (∀ x ∈ Iset, ∀ y ∈ Iset, ¬ Adj q x y) →
      (∀ x ∈ Iset, ∀ y : Fin 7, Adj q x y → y ∈ C) → Iset.card + 1 ≤ C.card) :
    IsGraph7 q Finset.univ adjG1 ∨ IsGraph7 q Finset.univ adjG2 ∨ IsGraph7 q Finset.univ adjG3 ∨
    IsGraph7 q Finset.univ adjG4 ∨ IsGraph7 q Finset.univ adjG5 := by
  classical
  let N (x : Fin 7) : Finset (Fin 7) := adjSet q Finset.univ x
  have hmemN {x y : Fin 7} : y ∈ N x ↔ Adj q x y := by simp [N, mem_adjSet]
  have hsum16 : ∑ x : Fin 7, (N x).card = 16 := by
    have h1 := sum_deg_eq_two_edges q Finset.univ
    have h2 : liveIn q Finset.univ = live q := by
      ext d; simp [liveIn]
    rw [h2, hcard] at h1; exact h1
  -- No two distinct non-adjacent vertices can share the same 2-element neighborhood (`C₄` twin killer)!
  have no_twins {a c u b : Fin 7} (hac : a ≠ c) (hnab : ¬ Adj q a c)
      (ha : N a = {u, b}) (hc : N c = {u, b}) : False := by
    have h1 := hsh {a, c} {u, b} (by rw [Finset.card_pair hac])
      (fun x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact fun h => h.ne rfl
        · exact hnab
        · exact fun h => hnab h.symm
        · exact fun h => h.ne rfl)
      (fun x hx y hxy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [← ha]; exact hmemN.mpr hxy
        · rw [← hc]; exact hmemN.mpr hxy)
    have h2 : ({u, b} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_pair hac] at h1; omega
  have other_nbr {x y : Fin 7} (hd : (N x).card = 2) (hxy : Adj q x y) :
      ∃ z : Fin 7, z ≠ x ∧ z ≠ y ∧ Adj q x z ∧ N x = {y, z} := by
    have hc : ((N x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (hmemN.mpr hxy), hd]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzm : z ∈ (N x).erase y := by rw [hz]; simp
    obtain ⟨hzy, hzx⟩ := Finset.mem_erase.mp hzm
    have hxz : Adj q x z := hmemN.mp hzx
    refine ⟨z, hxz.ne.symm, hzy, hxz, ?_⟩
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (hmemN.mpr hxy) (Finset.singleton_subset_iff.mpr hzx))
      (by rw [hd, Finset.card_pair hzy.symm])).symm
  -- Helper: given a permutation `v` of `Fin 7` (from 7 pairwise distinct elements) where every vertex's
  -- `N (v i)` equals the target's neighborhood image, we get `IsGraph7 q Finset.univ target`!
  have mk_iso (target : Fin 7 → Fin 7 → Prop) (v : Fin 7 → Fin 7) (hv : Function.Injective v)
      (hN : ∀ i j : Fin 7, v j ∈ N (v i) ↔ target i j) : IsGraph7 q Finset.univ target := by
    refine ⟨v, hv, ?_, fun i j => by rw [← hmemN]; exact hN i j⟩
    exact (Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hv]; simp)).symm
  -- Degree-sum excess `∑ (deg x - 2) = 2`, so some vertex `u` has `deg u ≥ 3`!
  have hex3 : ∃ u : Fin 7, 3 ≤ (N u).card := by
    by_contra! hle2
    have h14 : ∑ x : Fin 7, (N x).card ≤ 14 := by
      calc ∑ x : Fin 7, (N x).card ≤ ∑ _x : Fin 7, 2 := Finset.sum_le_sum fun x _ => by have := hle2 x; omega
        _ = 14 := by simp
    omega
  obtain ⟨u, hu3⟩ := hex3
  have hsum_er : ∑ x ∈ Finset.univ.erase u, (N x).card = 16 - (N u).card := by
    have := Finset.add_sum_erase Finset.univ (fun x => (N x).card) (Finset.mem_univ u)
    omega
  have hsum_er_ge : 12 ≤ ∑ x ∈ Finset.univ.erase u, (N x).card := by
    calc 12 = ∑ _x ∈ Finset.univ.erase u, 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num
      _ ≤ ∑ x ∈ Finset.univ.erase u, (N x).card := Finset.sum_le_sum fun x _ => hdeg2 x
  have hu_le4 : (N u).card ≤ 4 := by omega
  -- Split into `deg u = 4` (Case 1 → `G1`) vs `deg u = 3` (Case 2 → `G2..G5`)!
  rcases (by omega : (N u).card = 4 ∨ (N u).card = 3) with hu4 | hu3_eq
  · -- **CASE 1: `deg u = 4`, every `x ≠ u` has `deg x = 2` → `G1`!**
    have hother2 (x : Fin 7) (hx : x ≠ u) : (N x).card = 2 := by
      by_contra hne
      have h3 : 3 ≤ (N x).card := by have := hdeg2 x; dsimp only [N] at hne ⊢; omega
      have hge13 : 13 ≤ ∑ y ∈ Finset.univ.erase u, (N y).card := by
        have hxm : x ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
        rw [← Finset.add_sum_erase _ _ hxm]
        have h10 : 10 ≤ ∑ y ∈ (Finset.univ.erase u).erase x, (N y).card := by
          calc 10 = ∑ _y ∈ (Finset.univ.erase u).erase x, 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hxm, Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num
            _ ≤ ∑ y ∈ (Finset.univ.erase u).erase x, (N y).card := Finset.sum_le_sum fun y _ => hdeg2 y
        omega
      omega
    -- Helper: once we have a triangle `u - a - b - u` (`a ≠ b`, `Adj u a`, `Adj u b`, `Adj a b`),
    -- the remaining 4 vertices `{c, d, e, f}` form a 5-cycle `u - c - d - e - f - u`, giving `G1`!
    have htri_to_G1 {a b : Fin 7} (hau : Adj q u a) (hbu : Adj q u b) (hab : Adj q a b) :
        IsGraph7 q Finset.univ adjG1 := by
      have haN : N a = {u, b} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hmemN.mpr hau.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hab)))
        (by rw [hother2 a hau.ne.symm, Finset.card_pair hbu.ne])).symm
      have hbN : N b = {u, a} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hmemN.mpr hbu.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hab.symm)))
        (by rw [hother2 b hbu.ne.symm, Finset.card_pair hau.ne])).symm
      have hrem_Nu : ((N u \ {a, b}) : Finset (Fin 7)).card = 2 := by
        have hsub : ({a, b} : Finset (Fin 7)) ⊆ N u :=
          Finset.insert_subset (hmemN.mpr hau) (Finset.singleton_subset_iff.mpr (hmemN.mpr hbu))
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_pair hab.ne, hu4] at hc; omega
      obtain ⟨c, f, hcf, hcf_eq⟩ := Finset.card_eq_two.mp hrem_Nu
      have hcNu : c ∈ N u ∧ c ≠ a ∧ c ≠ b := by
        have := Finset.mem_sdiff.mp (hcf_eq ▸ Finset.mem_insert_self c {f})
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      have hfNu : f ∈ N u ∧ f ≠ a ∧ f ≠ b := by
        have := Finset.mem_sdiff.mp (hcf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
      have hcu : Adj q u c := hmemN.mp hcNu.1
      have hfu : Adj q u f := hmemN.mp hfNu.1
      have huN : N u = {a, b, c, f} := by
        have hsub : ({a, b, c, f} : Finset (Fin 7)) ⊆ N u :=
          Finset.insert_subset (hmemN.mpr hau) (Finset.insert_subset (hmemN.mpr hbu)
            (Finset.insert_subset hcNu.1 (Finset.singleton_subset_iff.mpr hfNu.1)))
        have hc4 : ({a, b, c, f} : Finset (Fin 7)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hab.ne, hcNu.2.1.symm, hfNu.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hcNu.2.2.symm, hfNu.2.2.symm]),
              Finset.card_pair hcf]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hu4, hc4])).symm
      -- Walk from `c`: `c - d - e - f`! Notice `c` cannot hit `a, b, f` (`a, b` saturated; if `Adj c f`,
      -- then `{u, a, b, c, f}` is closed of size 5, contradicting `hconn`!).
      obtain ⟨d, hdc, hdu, hcd, hcN⟩ := other_nbr (hother2 c hcu.ne.symm) hcu.symm
      have hda : d ≠ a := fun h => by subst h; have := hmemN.mpr hcd.symm; rw [haN] at this; simp [hcu.ne.symm, hcNu.2.2] at this
      have hdb : d ≠ b := fun h => by subst h; have := hmemN.mpr hcd.symm; rw [hbN] at this; simp [hcu.ne.symm, hcNu.2.1] at this
      have hdf : d ≠ f := fun h => by
        subst d
        have hfN : N f = {u, c} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hfu.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hcd.symm)))
          (by rw [hother2 f hfu.ne.symm, Finset.card_pair hcu.ne])).symm
        let T : Finset (Fin 7) := {u, a, b, c, f}
        have hT5 : T.card = 5 := by
          dsimp only [T]
          rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne, hcu.ne, hfu.ne]),
              Finset.card_insert_of_notMem (by simp [hab.ne, hcNu.2.1.symm, hfNu.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hcNu.2.2.symm, hfNu.2.2.symm]),
              Finset.card_pair hcf]
        have hTne : T ≠ Finset.univ := fun h => by have := congrArg Finset.card h; simp [hT5] at this
        obtain ⟨x, hxT, y, hyT, hxy⟩ := hconn T ⟨u, by simp [T]⟩ hTne
        have hyN : y ∈ N x := hmemN.mpr hxy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl | rfl | rfl
        · rw [huN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl | rfl | rfl <;> simp [T])
        · rw [haN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hbN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hcN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hfN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
      obtain ⟨e, hed, hec, hde, hdN⟩ := other_nbr (hother2 d hdu) hcd.symm
      have heu : e ≠ u := fun h => by
        subst e; have := hmemN.mpr hde.symm; rw [huN] at this; simp [hda, hdb, hdc, hdf] at this
      have hea : e ≠ a := fun h => by subst e; have := hmemN.mpr hde.symm; rw [haN] at this; simp [hdu, hdb] at this
      have heb : e ≠ b := fun h => by subst e; have := hmemN.mpr hde.symm; rw [hbN] at this; simp [hdu, hda] at this
      have hef : e ≠ f := fun h => by
        subst e
        have hS6 : ({u, a, b, c, d, f} : Finset (Fin 7)).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne, hcu.ne, hdu.symm, hfu.ne]),
              Finset.card_insert_of_notMem (by simp [hab.ne, hcNu.2.1.symm, hda.symm, hfNu.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hcNu.2.2.symm, hdb.symm, hfNu.2.2.symm]),
              Finset.card_insert_of_notMem (by simp [hdc.symm, hcf]),
              Finset.card_pair hdf]
        have hfN : N f = {u, d} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hfu.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hde.symm)))
          (by rw [hother2 f hfu.ne.symm, Finset.card_pair hdu.symm])).symm
        let T : Finset (Fin 7) := {u, a, b, c, d, f}
        have hTne : T ≠ Finset.univ := fun h => by have := congrArg Finset.card h; simp [T, hS6] at this
        obtain ⟨x, hxT, y, hyT, hxy⟩ := hconn T ⟨u, by simp [T]⟩ hTne
        have hyN : y ∈ N x := hmemN.mpr hxy
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [huN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl | rfl | rfl <;> simp [T])
        · rw [haN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hbN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hcN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hdN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
        · rw [hfN] at hyN; exact hyT (by simp only [Finset.mem_insert, Finset.mem_singleton] at hyN; rcases hyN with rfl | rfl <;> simp [T])
      -- Now `{u, a, b, c, d, e, f}` are all 7 vertices! So `f`'s other neighbor MUST be `e`!
      obtain ⟨z, hzf, hzu, hfz, hfN⟩ := other_nbr (hother2 f hfu.ne.symm) hfu.symm
      have hze : z = e := by
        have hcard7 : ({u, a, b, c, d, e, f} : Finset (Fin 7)).card = 7 := by
          rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne, hcu.ne, hdu.symm, heu.symm, hfu.ne]),
              Finset.card_insert_of_notMem (by simp [hab.ne, hcNu.2.1.symm, hda.symm, hea.symm, hfNu.2.1.symm]),
              Finset.card_insert_of_notMem (by simp [hcNu.2.2.symm, hdb.symm, heb.symm, hfNu.2.2.symm]),
              Finset.card_insert_of_notMem (by simp [hdc.symm, hec.symm, hcf]),
              Finset.card_insert_of_notMem (by simp [hed.symm, hdf]),
              Finset.card_pair hef]
        have huniv : ({u, a, b, c, d, e, f} : Finset (Fin 7)) = Finset.univ := Finset.eq_univ_of_card _ hcard7
        have hzm : z ∈ ({u, a, b, c, d, e, f} : Finset (Fin 7)) := huniv.symm ▸ Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
        rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hzu rfl).elim
        · have := hmemN.mpr hfz.symm; rw [haN] at this; simp [hfu.ne.symm, hfNu.2.2] at this
        · have := hmemN.mpr hfz.symm; rw [hbN] at this; simp [hfu.ne.symm, hfNu.2.1] at this
        · have := hmemN.mpr hfz.symm; rw [hcN] at this; simp [hfu.ne.symm, hdf.symm] at this
        · have := hmemN.mpr hfz.symm; rw [hdN] at this; simp [hcf.symm, hef.symm] at this
        · rfl
        · exact (hzf rfl).elim
      subst z
      have heN : N e = {d, f} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (hmemN.mpr hde.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hfz.symm)))
        (by rw [hother2 e heu, Finset.card_pair hdf])).symm
      -- Map: `0↦u, 1↦e, 2↦d, 3↦a, 4↦b, 5↦c, 6↦f` → `adjG1`!
      let v := mk7 u e d a b c f
      have hv_inj : Function.Injective v := fun i j h => by
        revert h; fin_cases i <;> fin_cases j <;>
          simp [v, mk7, hau.ne, hbu.ne, hcu.ne, hdu, heu, hfu.ne, hab.ne, hcNu.2.1, hcNu.2.2,
            hfNu.2.1, hfNu.2.2, hcf, hdc, hda, hdb, hdf, hed, hec, hea, heb, hef,
            hau.ne.symm, hbu.ne.symm, hcu.ne.symm, hdu.symm, heu.symm, hfu.ne.symm, hab.ne.symm,
            hcNu.2.1.symm, hcNu.2.2.symm, hfNu.2.1.symm, hfNu.2.2.symm, hcf.symm, hdc.symm,
            hda.symm, hdb.symm, hdf.symm, hed.symm, hec.symm, hea.symm, heb.symm, hef.symm]
      refine mk_iso adjG1 v hv_inj fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [v, mk7, adjG1, huN, haN, hbN, hcN, hdN, heN, hfN,
          hau.ne, hbu.ne, hcu.ne, hdu, heu, hfu.ne, hab.ne, hcNu.2.1, hcNu.2.2,
          hfNu.2.1, hfNu.2.2, hcf, hdc, hda, hdb, hdf, hed, hec, hea, heb, hef,
          hau.ne.symm, hbu.ne.symm, hcu.ne.symm, hdu.symm, heu.symm, hfu.ne.symm, hab.ne.symm,
          hcNu.2.1.symm, hcNu.2.2.symm, hfNu.2.1.symm, hfNu.2.2.symm, hcf.symm, hdc.symm,
          hda.symm, hdb.symm, hdf.symm, hed.symm, hec.symm, hea.symm, heb.symm, hef.symm]
    -- Now prove a triangle MUST exist at `u`! Pick any neighbor `a` of `u` and walk `u - a - b - ...`!
    obtain ⟨a, haNu⟩ := Finset.card_pos.mp (by omega : 0 < (N u).card)
    have hau : Adj q u a := hmemN.mp haNu
    obtain ⟨b, hba, hbu, hab, haN⟩ := other_nbr (hother2 a hau.ne.symm) hau.symm
    by_cases hbu_adj : Adj q u b
    · left; exact htri_to_G1 hau hbu_adj hab
    · obtain ⟨c, hcb, hca, hbc, hbN⟩ := other_nbr (hother2 b hbu) hab.symm
      have hcu_ne : c ≠ u := fun h => hbu_adj (h ▸ hbc.symm)
      by_cases hcu_adj : Adj q u c
      · -- 4-cycle `u - a - b - c - u`: `a, c` are non-adjacent twins with neighborhood `{u, b}`!
        have hcN : N c = {u, b} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hcu_adj.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hbc.symm)))
          (by rw [hother2 c hcu_ne, Finset.card_pair hbu.symm])).symm
        have hnac : ¬ Adj q a c := fun h => by
          have := hmemN.mpr h; rw [haN] at this; simp [hcu_ne, hcb] at this
        exact (no_twins hca.symm hnac haN hcN).elim
      · obtain ⟨d, hdc, hdb, hcd, hcN⟩ := other_nbr (hother2 c hcu_ne) hbc.symm
        have hdu_ne : d ≠ u := fun h => hcu_adj (h ▸ hcd.symm)
        have hda : d ≠ a := fun h => by
          subst d; have := hmemN.mpr hcd.symm; rw [haN] at this; simp [hcu_ne, hcb] at this
        by_cases hdu_adj : Adj q u d
        · -- 5-cycle `u - a - b - c - d - u`! The remaining 2 neighbors `x, y` of `u` form a triangle `u - x - y - u`!
          have hsub_ad : ({a, d} : Finset (Fin 7)) ⊆ N u :=
            Finset.insert_subset haNu (Finset.singleton_subset_iff.mpr (hmemN.mpr hdu_adj))
          have hrem2 : (N u \ {a, d}).card = 2 := by
            have := Finset.card_sdiff_add_card_eq_card hsub_ad; rw [Finset.card_pair hda.symm, hu4] at this; omega
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hrem2
          have hxNu : x ∈ N u ∧ x ≠ a ∧ x ≠ d := by
            have := Finset.mem_sdiff.mp (hxy_eq ▸ Finset.mem_insert_self x {y})
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
          have hyNu : y ∈ N u ∧ y ≠ a ∧ y ≠ d := by
            have := Finset.mem_sdiff.mp (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2⟩
          have hxu : Adj q u x := hmemN.mp hxNu.1
          have hyu : Adj q u y := hmemN.mp hyNu.1
          have hdN : N d = {u, c} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset (hmemN.mpr hdu_adj.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hcd.symm)))
            (by rw [hother2 d hdu_ne, Finset.card_pair hcu_ne.symm])).symm
          obtain ⟨z, hzx, hzu, hxz, _⟩ := other_nbr (hother2 x hxu.ne.symm) hxu.symm
          have hxb : x ≠ b := fun h => hbu_adj (h ▸ hxu)
          have hxc : x ≠ c := fun h => hcu_adj (h ▸ hxu)
          have hyb : y ≠ b := fun h => hbu_adj (h ▸ hyu)
          have hyc : y ≠ c := fun h => hcu_adj (h ▸ hyu)
          have hzy : z = y := by
            have hcard7 : ({u, a, b, c, d, x, y} : Finset (Fin 7)).card = 7 := by
              rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.symm, hcu_ne.symm, hdu_ne.symm, hxu.ne, hyu.ne]),
                  Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm, hxNu.2.1.symm, hyNu.2.1.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm, hxb.symm, hyb.symm]),
                  Finset.card_insert_of_notMem (by simp [hdc.symm, hxc.symm, hyc.symm]),
                  Finset.card_insert_of_notMem (by simp [hxNu.2.2.symm, hyNu.2.2.symm]),
                  Finset.card_pair hxy]
            have huniv : ({u, a, b, c, d, x, y} : Finset (Fin 7)) = Finset.univ := Finset.eq_univ_of_card _ hcard7
            have hzm : z ∈ ({u, a, b, c, d, x, y} : Finset (Fin 7)) := huniv.symm ▸ Finset.mem_univ z
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
            rcases hzm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hzu rfl).elim
            · have := hmemN.mpr hxz.symm; rw [haN] at this; simp [hxu.ne.symm, hxb] at this
            · have := hmemN.mpr hxz.symm; rw [hbN] at this; simp [hxNu.2.1, hxc] at this
            · have := hmemN.mpr hxz.symm; rw [hcN] at this; simp [hxb, hxNu.2.2] at this
            · have := hmemN.mpr hxz.symm; rw [hdN] at this; simp [hxu.ne.symm, hxc] at this
            · exact (hzx rfl).elim
            · rfl
          left; exact htri_to_G1 hxu hyu (hzy ▸ hxz)
        · -- Impossible: `N u \ {a}` has 3 elements, all outside `{u, a, b, c, d}` (5 distinct elements) → `5 + 3 = 8 > 7`!
          have hdisj : Disjoint ({u, a, b, c, d} : Finset (Fin 7)) (N u \ {a}) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨hzNu, hza⟩ := Finset.mem_sdiff.mp hz2
            have hzu : Adj q u z := hmemN.mp hzNu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hza
            rcases hz1 with rfl | rfl | rfl | rfl | rfl
            · exact hzu.ne rfl
            · exact hza rfl
            · exact hbu_adj hzu
            · exact hcu_adj hzu
            · exact hdu_adj hzu
          have h5 : ({u, a, b, c, d} : Finset (Fin 7)).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.symm, hcu_ne.symm, hdu_ne.symm]),
                Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
                Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
                Finset.card_pair hdc.symm]
          have h3 : (N u \ {a}).card = 3 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haNu)
            rw [hu4] at this; simp at this; omega
          have hle7 : ({u, a, b, c, d} ∪ (N u \ {a})).card ≤ 7 := (Finset.card_le_univ _).trans (by simp)
          rw [Finset.card_union_of_disjoint hdisj, h5, h3] at hle7; omega
  · -- **CASE 2: `deg u = 3`, so `∃ w ≠ u` with `deg w = 3` and all other 5 vertices have `deg = 2`!**
    have hex_w : ∃ w ∈ Finset.univ.erase u, 3 ≤ (N w).card := by
      by_contra! hle2
      have h12 : ∑ x ∈ Finset.univ.erase u, (N x).card ≤ 12 := by
        calc ∑ x ∈ Finset.univ.erase u, (N x).card
            ≤ ∑ _x ∈ Finset.univ.erase u, 2 := Finset.sum_le_sum fun x hx => by have := hle2 x hx; omega
          _ = 12 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num
      omega
    obtain ⟨w, hw_mem, hw3⟩ := hex_w
    have hwu : w ≠ u := (Finset.mem_erase.mp hw_mem).1
    have hsum_er2 : ∑ x ∈ (Finset.univ.erase u).erase w, (N x).card = 13 - (N w).card := by
      have := Finset.add_sum_erase (Finset.univ.erase u) (fun x => (N x).card) hw_mem
      omega
    have hsum_er2_ge : 10 ≤ ∑ x ∈ (Finset.univ.erase u).erase w, (N x).card := by
      calc 10 = ∑ _x ∈ (Finset.univ.erase u).erase w, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num
        _ ≤ ∑ x ∈ (Finset.univ.erase u).erase w, (N x).card := Finset.sum_le_sum fun x _ => hdeg2 x
    have hw3_eq : (N w).card = 3 := by omega
    have hother2 (x : Fin 7) (hxu : x ≠ u) (hxw : x ≠ w) : (N x).card = 2 := by
      by_contra hne
      have h3 : 3 ≤ (N x).card := by have := hdeg2 x; dsimp only [N] at hne ⊢; omega
      have hxm : x ∈ (Finset.univ.erase u).erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
      have h11 : 11 ≤ ∑ y ∈ (Finset.univ.erase u).erase w, (N y).card := by
        rw [← Finset.add_sum_erase _ _ hxm]
        have h8 : 8 ≤ ∑ y ∈ ((Finset.univ.erase u).erase w).erase x, (N y).card := by
          calc 8 = ∑ _y ∈ ((Finset.univ.erase u).erase w).erase x, 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hxm, Finset.card_erase_of_mem hw_mem,
                    Finset.card_erase_of_mem (Finset.mem_univ u)]; norm_num
            _ ≤ ∑ y ∈ ((Finset.univ.erase u).erase w).erase x, (N y).card := Finset.sum_le_sum fun y _ => hdeg2 y
        omega
      omega
    by_cases huw_adj : Adj q u w
    · -- **SUBCASE 2a: `Adj q u w` → delete edge `{u, w}` → 2-regular graph → `SixEdge.seven_eq_seven_classify` → `G4` or `G5`!**
      let duw : Die 7 := ⟨{u, w}, Finset.card_pair hwu.symm⟩
      let q' : Seven.Bias := Function.update q duw 0
      have hadj_q' (x y : Fin 7) : Adj q' x y ↔ Adj q x y ∧ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) := by
        constructor
        · rintro ⟨d, hd, hx, hy, hne⟩
          have hnd : d ≠ duw := fun h => by rw [h] at hd; rw [mem_live] at hd; simp [q'] at hd
          have hdq : d ∈ live q := by rw [mem_live] at hd ⊢; simpa [q', Function.update_of_ne hnd] using hd
          refine ⟨⟨d, hdq, hx, hy, hne⟩, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnd (Subtype.ext ((Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
              (by rw [Finset.card_pair hne, d.property])).symm))
          · exact hnd (Subtype.ext ((Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hx))
              (by rw [Finset.card_pair hne.symm, d.property])).symm))
        · rintro ⟨⟨d, hd, hx, hy, hne⟩, hnot⟩
          have hnd : d ≠ duw := fun h => by
            have hdeq : d.val = {u, w} := congrArg Subtype.val h
            rw [hdeq] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hne rfl
            · exact hnot (.inl ⟨rfl, rfl⟩)
            · exact hnot (.inr ⟨rfl, rfl⟩)
            · exact hne rfl
          refine ⟨d, ?_, hx, hy, hne⟩
          rw [mem_live]; simpa [q', Function.update_of_ne hnd] using mem_live.mp hd
      have hdeg2_q' (x : Fin 7) : (adjSet q' Finset.univ x).card = 2 := by
        by_cases hxu : x = u
        · subst x
          have heq : adjSet q' Finset.univ u = (N u).erase w := by
            ext y; simp only [Finset.mem_erase, hmemN, mem_adjSet, Finset.mem_univ, true_and, hadj_q']
            by_cases hyw : y = w <;> simp [hyw, hwu, hwu.symm]
          rw [heq, Finset.card_erase_of_mem (hmemN.mpr huw_adj), hu3_eq]
        · by_cases hxw : x = w
          · subst x
            have heq : adjSet q' Finset.univ w = (N w).erase u := by
              ext y; simp only [Finset.mem_erase, hmemN, mem_adjSet, Finset.mem_univ, true_and, hadj_q']
              by_cases hyu : y = u <;> simp [hyu, hwu, hwu.symm]
            rw [heq, Finset.card_erase_of_mem (hmemN.mpr huw_adj.symm), hw3_eq]
          · have heq : adjSet q' Finset.univ x = N x := by
              ext y; simp only [hmemN, mem_adjSet, Finset.mem_univ, true_and, hadj_q']
              exact ⟨fun h => h.1, fun h => ⟨h, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction⟩⟩
            rw [heq, hother2 x hxu hxw]
      rcases seven_eq_seven_classify q' hdeg2_q' with ⟨e, he_inj, he_adj⟩ | ⟨e, he_inj, he_adj⟩
      · -- `q'` is `C₇` (`e 0 - e 1 - ... - e 6 - e 0`), and `q = q' ∪ {u, w}`!
        have he_bij := Finite.injective_iff_bijective.mp he_inj
        obtain ⟨iu, hiu⟩ := he_bij.2 u
        obtain ⟨iw, hiw⟩ := he_bij.2 w
        have hnot_q' : ¬ Adj q' (e iu) (e iw) := by rw [hiu, hiw, hadj_q']; intro h; exact h.2 (.inl ⟨rfl, rfl⟩)
        have hne_iw : iw ≠ iu ∧ iw ≠ iu + 1 ∧ iu ≠ iw + 1 := by
          refine ⟨fun h => hwu (by rw [← hiw, ← hiu, h]),
            fun h => hnot_q' ((he_adj iu iw).mpr (.inl h)),
            fun h => hnot_q' ((he_adj iu iw).mpr (.inr h))⟩
        -- Shift cycle so `u = c 0`, `w = c d` with `d ∈ {2, 3, 4, 5}`!
        let d : Fin 7 := iw - iu
        have hd_cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
          have h1 : iw - iu ≠ 0 := fun h => hne_iw.1 (by revert h; fin_cases iw <;> fin_cases iu <;> decide)
          have h2 : iw - iu ≠ 1 := fun h => hne_iw.2.1 (by revert h; fin_cases iw <;> fin_cases iu <;> decide)
          have h6 : iw - iu ≠ 6 := fun h => hne_iw.2.2 (by revert h; fin_cases iw <;> fin_cases iu <;> decide)
          change iw - iu = 2 ∨ iw - iu = 3 ∨ iw - iu = 4 ∨ iw - iu = 5
          revert h1 h2 h6; fin_cases iw <;> fin_cases iu <;> decide
        -- Helper: for any cycle indexing `c` with `c 0 = u` and `c 2 = w` → `G4`; `c 0 = u` and `c 3 = w` → `G5`!
        have hG4_of (c : Fin 7 → Fin 7) (hc_inj : Function.Injective c)
            (hc_adj : ∀ i j : Fin 7, Adj q' (c i) (c j) ↔ (j = i + 1 ∨ i = j + 1))
            (hc0 : c 0 = u) (hc2 : c 2 = w) : IsGraph7 q Finset.univ adjG4 := by
          let v := mk7 (c 0) (c 2) (c 5) (c 4) (c 3) (c 6) (c 1)
          have hv_inj : Function.Injective v := fun i j h => by
            fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := hc_inj h; revert this; decide)
          refine mk_iso adjG4 v hv_inj fun i j => ?_
          rw [hmemN]
          have hiff (a b : Fin 7) : Adj q (c a) (c b) ↔ (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) := by
            by_cases hab : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
            · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hc0, hc2, huw_adj]
              · simp [hc0, hc2, huw_adj.symm]
            · have hnot : ¬ ((c a = u ∧ c b = w) ∨ (c a = w ∧ c b = u)) := by
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hab (.inl ⟨hc_inj (h1.trans hc0.symm), hc_inj (h2.trans hc2.symm)⟩)
                · exact hab (.inr ⟨hc_inj (h1.trans hc2.symm), hc_inj (h2.trans hc0.symm)⟩)
              have hq : Adj q (c a) (c b) ↔ Adj q' (c a) (c b) := by rw [hadj_q']; simp [hnot]
              rw [hq, hc_adj]; simp [hab]
          fin_cases i <;> fin_cases j <;> simp only [v, mk7, adjG4, hiff] <;> decide
        have hG5_of (c : Fin 7 → Fin 7) (hc_inj : Function.Injective c)
            (hc_adj : ∀ i j : Fin 7, Adj q' (c i) (c j) ↔ (j = i + 1 ∨ i = j + 1))
            (hc0 : c 0 = u) (hc3 : c 3 = w) : IsGraph7 q Finset.univ adjG5 := by
          let v := mk7 (c 0) (c 5) (c 2) (c 3) (c 4) (c 1) (c 6)
          have hv_inj : Function.Injective v := fun i j h => by
            fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := hc_inj h; revert this; decide)
          refine mk_iso adjG5 v hv_inj fun i j => ?_
          rw [hmemN]
          have hiff (a b : Fin 7) : Adj q (c a) (c b) ↔ (b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by
            by_cases hab : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
            · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hc0, hc3, huw_adj]
              · simp [hc0, hc3, huw_adj.symm]
            · have hnot : ¬ ((c a = u ∧ c b = w) ∨ (c a = w ∧ c b = u)) := by
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hab (.inl ⟨hc_inj (h1.trans hc0.symm), hc_inj (h2.trans hc3.symm)⟩)
                · exact hab (.inr ⟨hc_inj (h1.trans hc3.symm), hc_inj (h2.trans hc0.symm)⟩)
              have hq : Adj q (c a) (c b) ↔ Adj q' (c a) (c b) := by rw [hadj_q']; simp [hnot]
              rw [hq, hc_adj]; simp [hab]
          fin_cases i <;> fin_cases j <;> simp only [v, mk7, adjG5, hiff] <;> decide
        rcases hd_cases with hd2 | hd3 | hd4 | hd5
        · right; right; right; left
          refine hG4_of (fun k => e (iu + k)) (fun i j h => by have := he_inj h; exact add_left_cancel this)
            (fun i j => by rw [he_adj]; fin_cases iu <;> fin_cases i <;> fin_cases j <;> decide)
            (by simpa using hiu) (by
              have hEq : iu + 2 = iw := by revert hd2; dsimp only [d]; fin_cases iu <;> fin_cases iw <;> decide
              rw [hEq]; exact hiw)
        · right; right; right; right
          refine hG5_of (fun k => e (iu + k)) (fun i j h => by have := he_inj h; exact add_left_cancel this)
            (fun i j => by rw [he_adj]; fin_cases iu <;> fin_cases i <;> fin_cases j <;> decide)
            (by simpa using hiu) (by
              have hEq : iu + 3 = iw := by revert hd3; dsimp only [d]; fin_cases iu <;> fin_cases iw <;> decide
              rw [hEq]; exact hiw)
        · right; right; right; right
          refine hG5_of (fun k => e (iu - k)) (fun i j h => by have := he_inj h; exact sub_right_inj.mp this)
            (fun i j => by rw [he_adj]; fin_cases iu <;> fin_cases i <;> fin_cases j <;> decide)
            (by simpa using hiu) (by
              have hEq : iu - 3 = iw := by revert hd4; dsimp only [d]; fin_cases iu <;> fin_cases iw <;> decide
              rw [hEq]; exact hiw)
        · right; right; right; left
          refine hG4_of (fun k => e (iu - k)) (fun i j h => by have := he_inj h; exact sub_right_inj.mp this)
            (fun i j => by rw [he_adj]; fin_cases iu <;> fin_cases i <;> fin_cases j <;> decide)
            (by simpa using hiu) (by
              have hEq : iu - 2 = iw := by revert hd5; dsimp only [d]; fin_cases iu <;> fin_cases iw <;> decide
              rw [hEq]; exact hiw)
      · -- `q'` is `C₃ + C₄`! By `hconn`, `{u, w}` must cross between `C₃` and `C₄`, so EXACTLY ONE of `{u, w}` lies in `C₄`!
        -- Its two `C₄`-neighbors are degree-2 twins in `q` → `no_twins` contradiction!
        have he_bij := Finite.injective_iff_bijective.mp he_inj
        obtain ⟨iu, hiu⟩ := he_bij.2 u
        obtain ⟨iw, hiw⟩ := he_bij.2 w
        let C3 : Finset (Fin 7) := ({0, 1, 2} : Finset (Fin 7)).image e
        have hC3_ne : C3 ≠ Finset.univ := fun h => by
          have := congrArg Finset.card h; rw [Finset.card_image_of_injective _ he_inj] at this; simp at this
        obtain ⟨x, hxC3, y, hyC3, hxy⟩ := hconn C3 ⟨e 0, Finset.mem_image_of_mem e (by simp)⟩ hC3_ne
        have hxy_not_q' : ¬ Adj q' x y := fun h => by
          obtain ⟨ix, hix, rfl⟩ := Finset.mem_image.mp hxC3
          obtain ⟨iy, rfl⟩ := he_bij.2 y
          have h1 := (he_adj ix iy).mp h
          apply hyC3; apply Finset.mem_image_of_mem e
          revert h1 hix; fin_cases ix <;> fin_cases iy <;> decide
        have hxy_uw : (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
          by_contra hnot; exact hxy_not_q' ((hadj_q' x y).mpr ⟨hxy, hnot⟩)
        -- Helper: if `e a` and `e c` (`a, c ∈ {3,4,5,6}`) are NOT in `{u, w}` and share `q'`-neighbors `{e p, e q0}`, contradiction!
        have hkill_c4 (a c p0 q0 : Fin 7) (hac : a ≠ c) (hnp : ¬ Adj q' (e a) (e c))
            (hau' : e a ≠ u) (haw' : e a ≠ w) (hcu' : e c ≠ u) (hcw' : e c ≠ w)
            (ha_n : ∀ j : Fin 7, Adj q' (e a) (e j) ↔ j = p0 ∨ j = q0)
            (hc_n : ∀ j : Fin 7, Adj q' (e c) (e j) ↔ j = p0 ∨ j = q0) : False := by
          have hNa : N (e a) = {e p0, e q0} := by
            ext z; obtain ⟨j, rfl⟩ := he_bij.2 z
            rw [hmemN, Finset.mem_insert, Finset.mem_singleton]
            have hq : Adj q (e a) (e j) ↔ Adj q' (e a) (e j) := by
              rw [hadj_q']; simp [hau', haw']
            rw [hq, ha_n]; exact ⟨fun h => h.imp (congrArg e) (congrArg e), fun h => h.imp (fun h' => he_inj h') (fun h' => he_inj h')⟩
          have hNc : N (e c) = {e p0, e q0} := by
            ext z; obtain ⟨j, rfl⟩ := he_bij.2 z
            rw [hmemN, Finset.mem_insert, Finset.mem_singleton]
            have hq : Adj q (e c) (e j) ↔ Adj q' (e c) (e j) := by
              rw [hadj_q']; simp [hcu', hcw']
            rw [hq, hc_n]; exact ⟨fun h => h.imp (congrArg e) (congrArg e), fun h => h.imp (fun h' => he_inj h') (fun h' => he_inj h')⟩
          have hnac : ¬ Adj q (e a) (e c) := fun h => hnp ((hadj_q' _ _).mpr ⟨h, by simp [hau', haw']⟩)
          exact no_twins (fun h => hac (he_inj h)) hnac hNa hNc
        -- Exactly one of `iu, iw` lies in `{0,1,2}` and the other in `{3,4,5,6}`!
        have hcross : (iu ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ iw ∈ ({3, 4, 5, 6} : Finset (Fin 7))) ∨
                      (iw ∈ ({0, 1, 2} : Finset (Fin 7)) ∧ iu ∈ ({3, 4, 5, 6} : Finset (Fin 7))) := by
          rcases hxy_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; constructor
            · obtain ⟨ix, hix, hEq⟩ := Finset.mem_image.mp hxC3; rw [he_inj (hiu.trans hEq.symm)]; exact hix
            · have hni : iw ∉ ({0, 1, 2} : Finset (Fin 7)) := fun hm => hyC3 (hiw ▸ Finset.mem_image_of_mem e hm)
              revert hni; fin_cases iw <;> decide
          · right; constructor
            · obtain ⟨ix, hix, hEq⟩ := Finset.mem_image.mp hxC3; rw [he_inj (hiw.trans hEq.symm)]; exact hix
            · have hni : iu ∉ ({0, 1, 2} : Finset (Fin 7)) := fun hm => hyC3 (hiu ▸ Finset.mem_image_of_mem e hm)
              revert hni; fin_cases iu <;> decide
        exfalso
        rcases hcross with ⟨hu012, hw3456⟩ | ⟨hw012, hu3456⟩
        · have h_in_3456 : ∀ k ∈ ({3, 4, 5, 6} : Finset (Fin 7)), e k ≠ u := fun k hk h => by
            have := he_inj (h.trans hiu.symm); subst this; revert hu012 hk; fin_cases k <;> decide
          fin_cases iw <;> simp at hw3456
          · exact hkill_c4 4 6 3 5 (by decide) (by rw [he_adj]; decide)
              (h_in_3456 4 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (h_in_3456 6 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 3 5 4 6 (by decide) (by rw [he_adj]; decide)
              (h_in_3456 3 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (h_in_3456 5 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 4 6 3 5 (by decide) (by rw [he_adj]; decide)
              (h_in_3456 4 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (h_in_3456 6 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 3 5 4 6 (by decide) (by rw [he_adj]; decide)
              (h_in_3456 3 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (h_in_3456 5 (by simp)) (fun h => by have := he_inj (h.trans hiw.symm); simp at this)
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
        · have h_in_3456 : ∀ k ∈ ({3, 4, 5, 6} : Finset (Fin 7)), e k ≠ w := fun k hk h => by
            have := he_inj (h.trans hiw.symm); subst this; revert hw012 hk; fin_cases k <;> decide
          fin_cases iu <;> simp at hu3456
          · exact hkill_c4 4 6 3 5 (by decide) (by rw [he_adj]; decide)
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 4 (by simp))
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 6 (by simp))
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 3 5 4 6 (by decide) (by rw [he_adj]; decide)
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 3 (by simp))
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 5 (by simp))
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 4 6 3 5 (by decide) (by rw [he_adj]; decide)
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 4 (by simp))
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 6 (by simp))
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
          · exact hkill_c4 3 5 4 6 (by decide) (by rw [he_adj]; decide)
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 3 (by simp))
              (fun h => by have := he_inj (h.trans hiu.symm); simp at this) (h_in_3456 5 (by simp))
              (fun j => by rw [he_adj]; fin_cases j <;> decide) (fun j => by rw [he_adj]; fin_cases j <;> decide)
    · -- **SUBCASE 2b: `¬ Adj q u w` → `G2` (`Θ(2,3,3)`) or `G3` (`C₃-P₂-C₃`)!**
      obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, huN⟩ := Finset.card_eq_three.mp hu3_eq
      have hau : Adj q u a := hmemN.mp (huN ▸ by simp)
      have hbu : Adj q u b := hmemN.mp (huN ▸ by simp)
      have hcu : Adj q u c := hmemN.mp (huN ▸ by simp)
      have haw : a ≠ w := fun h => huw_adj (h ▸ hau)
      have hbw : b ≠ w := fun h => huw_adj (h ▸ hbu)
      have hcw : c ≠ w := fun h => huw_adj (h ▸ hcu)
      -- Helper: if ANY two of `{a, b, c}` are adjacent (say `x, y`, with 3rd `z`), forced `G3`!
      have htri_G3 {x y z : Fin 7} (hxy : Adj q x y) (hxz : x ≠ z) (hyz : y ≠ z)
          (hx_u : Adj q u x) (hy_u : Adj q u y) (hz_u : Adj q u z)
          (hx_w : x ≠ w) (hy_w : y ≠ w) (hz_w : z ≠ w) (hNu_eq : N u = {x, y, z}) :
          IsGraph7 q Finset.univ adjG3 := by
        have hxN : N x = {u, y} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hx_u.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hxy)))
          (by rw [hother2 x hx_u.ne.symm hx_w, Finset.card_pair hy_u.ne])).symm
        have hyN : N y = {u, x} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hy_u.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hxy.symm)))
          (by rw [hother2 y hy_u.ne.symm hy_w, Finset.card_pair hx_u.ne])).symm
        -- Look at `V \ {u, x, y, z}`: size 3, contains `w`, so `{w, d, e}`!
        have hS4 : ({u, x, y, z} : Finset (Fin 7)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hx_u.ne, hy_u.ne, hz_u.ne]),
              Finset.card_insert_of_notMem (by simp [hxy.ne, hxz]), Finset.card_pair hyz]
        have hrem3 : (Finset.univ \ ({u, x, y, z} : Finset (Fin 7))).card = 3 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, x, y, z} : Finset (Fin 7)))
          rw [hS4] at this; simp at this; omega
        have hw_rem : w ∈ Finset.univ \ ({u, x, y, z} : Finset (Fin 7)) := by
          simp [hwu, hx_w.symm, hy_w.symm, hz_w.symm]
        have hrem2 : ((Finset.univ \ ({u, x, y, z} : Finset (Fin 7))).erase w).card = 2 := by
          rw [Finset.card_erase_of_mem hw_rem, hrem3]
        obtain ⟨d, e, hde, hde_eq⟩ := Finset.card_eq_two.mp hrem2
        have hd_m := Finset.mem_erase.mp (hde_eq ▸ Finset.mem_insert_self d {e})
        have he_m := Finset.mem_erase.mp (hde_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e))
        have hdw : d ≠ w := hd_m.1; have hew : e ≠ w := he_m.1
        have hd_n4 : d ≠ u ∧ d ≠ x ∧ d ≠ y ∧ d ≠ z := by
          have := (Finset.mem_sdiff.mp hd_m.2).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
        have he_n4 : e ≠ u ∧ e ≠ x ∧ e ≠ y ∧ e ≠ z := by
          have := (Finset.mem_sdiff.mp he_m.2).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
        -- `w` has degree 3 and cannot be adjacent to `u, x, y` (since `¬ Adj u w` and `N x = {u, y}, N y = {u, x}`)!
        -- So `N w ⊆ {z, d, e}` (card 3), hence `N w = {z, d, e}`!!
        have hwN : N w = {z, d, e} := by
          have hsub : N w ⊆ {z, d, e} := fun v hv => by
            have hwv : Adj q w v := hmemN.mp hv
            have hvu : v ≠ u := fun h => huw_adj (h ▸ hwv.symm)
            have hvx : v ≠ x := fun h => by subst h; have := hmemN.mpr hwv.symm; rw [hxN] at this; simp [hwu, hy_w.symm] at this
            have hvy : v ≠ y := fun h => by subst h; have := hmemN.mpr hwv.symm; rw [hyN] at this; simp [hwu, hx_w.symm] at this
            have hvw : v ≠ w := hwv.ne.symm
            by_cases hvz : v = z
            · simp [hvz]
            · have hv_rem : v ∈ (Finset.univ \ ({u, x, y, z} : Finset (Fin 7))).erase w :=
                Finset.mem_erase.mpr ⟨hvw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvu, hvx, hvy, hvz]⟩⟩
              rw [hde_eq] at hv_rem; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_rem
              rcases hv_rem with rfl | rfl <;> simp
          have hc3 : ({z, d, e} : Finset (Fin 7)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hd_n4.2.2.2.symm, he_n4.2.2.2.symm]), Finset.card_pair hde]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hw3_eq, hc3])
        have hzw : Adj q z w := (hmemN.mp (hwN ▸ by simp)).symm
        have hdw_adj : Adj q w d := hmemN.mp (hwN ▸ by simp)
        have hew_adj : Adj q w e := hmemN.mp (hwN ▸ by simp)
        have hzN : N z = {u, w} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hz_u.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hzw)))
          (by rw [hother2 z hz_u.ne.symm hz_w, Finset.card_pair hwu.symm])).symm
        -- Now `d` has deg 2, `w ∈ N d`, and `u, x, y, z` are all saturated! So `d`'s other neighbor MUST be `e`!
        obtain ⟨v, hvd, hvw, hdv, hdN⟩ := other_nbr (hother2 d hd_n4.1 hdw) hdw_adj.symm
        have hve : v = e := by
          by_contra hne
          have hvu : v ≠ u := fun h => by subst h; have := hmemN.mpr hdv.symm; rw [hNu_eq] at this; simp [hd_n4.2.1, hd_n4.2.2.1, hd_n4.2.2.2] at this
          have hvx : v ≠ x := fun h => by subst h; have := hmemN.mpr hdv.symm; rw [hxN] at this; simp [hd_n4.1, hd_n4.2.2.1] at this
          have hvy : v ≠ y := fun h => by subst h; have := hmemN.mpr hdv.symm; rw [hyN] at this; simp [hd_n4.1, hd_n4.2.1] at this
          have hvz : v ≠ z := fun h => by subst h; have := hmemN.mpr hdv.symm; rw [hzN] at this; simp [hd_n4.1, hdw] at this
          have hv_rem : v ∈ (Finset.univ \ ({u, x, y, z} : Finset (Fin 7))).erase w :=
            Finset.mem_erase.mpr ⟨hvw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvu, hvx, hvy, hvz]⟩⟩
          rw [hde_eq] at hv_rem; simp [hvd, hne] at hv_rem
        subst v
        have heN : N e = {w, d} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (hmemN.mpr hew_adj.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr hdv.symm)))
          (by rw [hother2 e he_n4.1 hew, Finset.card_pair hdw.symm])).symm
        -- Map: `0↦u, 1↦w, 2↦x, 3↦d, 4↦e, 5↦y, 6↦z` → `adjG3`!
        let f7 := mk7 u w x d e y z
        have hf_inj : Function.Injective f7 := fun i j h => by
          revert h; fin_cases i <;> fin_cases j <;>
            simp [f7, mk7, hwu, hwu.symm, hx_u.ne, hx_u.ne.symm, hy_u.ne, hy_u.ne.symm, hz_u.ne, hz_u.ne.symm,
              hx_w, hx_w.symm, hy_w, hy_w.symm, hz_w, hz_w.symm, hxy.ne, hxy.ne.symm, hxz, hxz.symm, hyz, hyz.symm,
              hdw, hdw.symm, hew, hew.symm, hde, hde.symm, hd_n4.1, hd_n4.1.symm, hd_n4.2.1, hd_n4.2.1.symm,
              hd_n4.2.2.1, hd_n4.2.2.1.symm, hd_n4.2.2.2, hd_n4.2.2.2.symm, he_n4.1, he_n4.1.symm,
              he_n4.2.1, he_n4.2.1.symm, he_n4.2.2.1, he_n4.2.2.1.symm, he_n4.2.2.2, he_n4.2.2.2.symm]
        refine mk_iso adjG3 f7 hf_inj fun i j => ?_
        fin_cases i <;> fin_cases j <;>
          simp [f7, mk7, adjG3, hNu_eq, hwN, hxN, hyN, hzN, hdN, heN,
            hwu, hwu.symm, hx_u.ne, hx_u.ne.symm, hy_u.ne, hy_u.ne.symm, hz_u.ne, hz_u.ne.symm,
            hx_w, hx_w.symm, hy_w, hy_w.symm, hz_w, hz_w.symm, hxy.ne, hxy.ne.symm, hxz, hxz.symm, hyz, hyz.symm,
            hdw, hdw.symm, hew, hew.symm, hde, hde.symm, hd_n4.1, hd_n4.1.symm, hd_n4.2.1, hd_n4.2.1.symm,
            hd_n4.2.2.1, hd_n4.2.2.1.symm, hd_n4.2.2.2, hd_n4.2.2.2.symm, he_n4.1, he_n4.1.symm,
            he_n4.2.1, he_n4.2.1.symm, he_n4.2.2.1, he_n4.2.2.1.symm, he_n4.2.2.2, he_n4.2.2.2.symm]
      by_cases hab : Adj q a b
      · right; right; left; exact htri_G3 hab hac_ne hbc_ne hau hbu hcu haw hbw hcw huN
      · by_cases hac : Adj q a c
        · right; right; left; exact htri_G3 hac hab_ne hbc_ne.symm hau hcu hbu haw hcw hbw (by rw [huN]; ext t; simp; tauto)
        · by_cases hbc : Adj q b c
          · right; right; left; exact htri_G3 hbc hab_ne.symm hac_ne.symm hbu hcu hau hbw hcw haw (by rw [huN]; ext t; simp; tauto)
          · -- `{a, b, c}` is an independent set! Their other neighbors `a', b', c'` lie in `V \ {u, a, b, c}` (card 3),
            -- and by `no_twins` they are pairwise distinct → `{a', b', c'} = V \ {u, a, b, c}` → one is `w` → **`G2`**!
            obtain ⟨a', ha'a, ha'u, haa', haN⟩ := other_nbr (hother2 a hau.ne.symm haw) hau.symm
            obtain ⟨b', hb'b, hb'u, hbb', hbN⟩ := other_nbr (hother2 b hbu.ne.symm hbw) hbu.symm
            obtain ⟨c', hc'c, hc'u, hcc', hcN⟩ := other_nbr (hother2 c hcu.ne.symm hcw) hcu.symm
            have ha'b' : a' ≠ b' := fun h => no_twins hab_ne hab haN (h ▸ hbN)
            have ha'c' : a' ≠ c' := fun h => no_twins hac_ne hac haN (h ▸ hcN)
            have hb'c' : b' ≠ c' := fun h => no_twins hbc_ne hbc hbN (h ▸ hcN)
            have ha'_out : a' ∉ ({u, a, b, c} : Finset (Fin 7)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha'u, ha'a, fun h => hab (h ▸ haa'), fun h => hac (h ▸ haa')⟩
            have hb'_out : b' ∉ ({u, a, b, c} : Finset (Fin 7)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hb'u, fun h => hab (h ▸ hbb').symm, hb'b, fun h => hbc (h ▸ hbb')⟩
            have hc'_out : c' ∉ ({u, a, b, c} : Finset (Fin 7)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hc'u, fun h => hac (h ▸ hcc').symm, fun h => hbc (h ▸ hcc').symm, hc'c⟩
            have hS4 : ({u, a, b, c} : Finset (Fin 7)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne, hcu.ne]),
                  Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
            have hrem_eq : Finset.univ \ ({u, a, b, c} : Finset (Fin 7)) = {a', b', c'} := by
              have hsub : ({a', b', c'} : Finset (Fin 7)) ⊆ Finset.univ \ {u, a, b, c} :=
                Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha'_out⟩)
                  (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb'_out⟩)
                    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc'_out⟩)))
              have hc3 : ({a', b', c'} : Finset (Fin 7)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [ha'b', ha'c']), Finset.card_pair hb'c']
              have hrem3 : (Finset.univ \ ({u, a, b, c} : Finset (Fin 7))).card = 3 := by
                have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, a, b, c} : Finset (Fin 7)))
                rw [hS4] at this; simp at this; omega
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hrem3])).symm
            have hw_in : w ∈ ({a', b', c'} : Finset (Fin 7)) := by
              rw [← hrem_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu, haw.symm, hbw.symm, hcw.symm]⟩
            -- Helper: once we label `{a, b, c} = {x, y, z}` with `z' = w`, `x', y'` distinct from `w`, we get `G2`!
            have hmk_G2 {x y z x' y' : Fin 7}
                (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
                (hx'y' : x' ≠ y') (hx'w : x' ≠ w) (hy'w : y' ≠ w)
                (hxu : Adj q u x) (hyu : Adj q u y) (hzu : Adj q u z)
                (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w)
                (hNu_eq : N u = {x, y, z})
                (hxN : N x = {u, x'}) (hyN : N y = {u, y'}) (hzN : N z = {u, w})
                (hx'_out : x' ∉ ({u, x, y, z} : Finset (Fin 7)))
                (hy'_out : y' ∉ ({u, x, y, z} : Finset (Fin 7))) :
                IsGraph7 q Finset.univ adjG2 := by
              have hxx' : Adj q x x' := hmemN.mp (hxN ▸ by simp)
              have hyy' : Adj q y y' := hmemN.mp (hyN ▸ by simp)
              have hzw_adj : Adj q z w := hmemN.mp (hzN ▸ by simp)
              have hx'_4 : x' ≠ u ∧ x' ≠ x ∧ x' ≠ y ∧ x' ≠ z := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'_out; exact ⟨hx'_out.1, hx'_out.2.1, hx'_out.2.2.1, hx'_out.2.2.2⟩
              have hy'_4 : y' ≠ u ∧ y' ≠ x ∧ y' ≠ y ∧ y' ≠ z := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'_out; exact ⟨hy'_out.1, hy'_out.2.1, hy'_out.2.2.1, hy'_out.2.2.2⟩
              -- `N w ⊆ {z, x', y'}` (cannot touch `u, x, y, w`), and both have card 3 → `N w = {z, x', y'}`!
              have hwN : N w = {z, x', y'} := by
                have hcard7 : ({u, x, y, z, w, x', y'} : Finset (Fin 7)).card = 7 := by
                  rw [Finset.card_insert_of_notMem (by simp [hxu.ne, hyu.ne, hzu.ne, hwu.symm, hx'_4.1.symm, hy'_4.1.symm]),
                      Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw, hx'_4.2.1.symm, hy'_4.2.1.symm]),
                      Finset.card_insert_of_notMem (by simp [hyz, hyw, hx'_4.2.2.1.symm, hy'_4.2.2.1.symm]),
                      Finset.card_insert_of_notMem (by simp [hzw, hx'_4.2.2.2.symm, hy'_4.2.2.2.symm]),
                      Finset.card_insert_of_notMem (by simp [hx'w.symm, hy'w.symm]),
                      Finset.card_pair hx'y']
                have huniv := Finset.eq_univ_of_card _ hcard7
                have hsub : N w ⊆ {z, x', y'} := fun v hv => by
                  have hwv : Adj q w v := hmemN.mp hv
                  have hvm : v ∈ ({u, x, y, z, w, x', y'} : Finset (Fin 7)) := huniv.symm ▸ Finset.mem_univ v
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
                  rcases hvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact (huw_adj hwv.symm).elim
                  · have := hmemN.mpr hwv.symm; rw [hxN] at this; simp [hwu, hx'w.symm] at this
                  · have := hmemN.mpr hwv.symm; rw [hyN] at this; simp [hwu, hy'w.symm] at this
                  · simp
                  · exact (hwv.ne rfl).elim
                  · simp
                  · simp
                have hc3 : ({z, x', y'} : Finset (Fin 7)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hx'_4.2.2.2.symm, hy'_4.2.2.2.symm]), Finset.card_pair hx'y']
                exact Finset.eq_of_subset_of_card_le hsub (by rw [hw3_eq, hc3])
              have hx'N : N x' = {x, w} := (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset (hmemN.mpr hxx'.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr (hmemN.mp (hwN ▸ by simp)).symm)))
                (by rw [hother2 x' hx'_4.1 hx'w, Finset.card_pair hxw])).symm
              have hy'N : N y' = {y, w} := (Finset.eq_of_subset_of_card_le
                (Finset.insert_subset (hmemN.mpr hyy'.symm) (Finset.singleton_subset_iff.mpr (hmemN.mpr (hmemN.mp (hwN ▸ by simp)).symm)))
                (by rw [hother2 y' hy'_4.1 hy'w, Finset.card_pair hyw])).symm
              -- Map: `0↦u, 1↦w, 2↦y', 3↦x', 4↦x, 5↦y, 6↦z` → `adjG2`!
              let f7 := mk7 u w y' x' x y z
              have hf_inj : Function.Injective f7 := fun i j h => by
                revert h; fin_cases i <;> fin_cases j <;>
                  simp [f7, mk7, hwu, hwu.symm, hxu.ne, hxu.ne.symm, hyu.ne, hyu.ne.symm, hzu.ne, hzu.ne.symm,
                    hxw, hxw.symm, hyw, hyw.symm, hzw, hzw.symm, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm,
                    hx'y', hx'y'.symm, hx'w, hx'w.symm, hy'w, hy'w.symm, hx'_4.1, hx'_4.1.symm, hx'_4.2.1, hx'_4.2.1.symm,
                    hx'_4.2.2.1, hx'_4.2.2.1.symm, hx'_4.2.2.2, hx'_4.2.2.2.symm, hy'_4.1, hy'_4.1.symm,
                    hy'_4.2.1, hy'_4.2.1.symm, hy'_4.2.2.1, hy'_4.2.2.1.symm, hy'_4.2.2.2, hy'_4.2.2.2.symm]
              refine mk_iso adjG2 f7 hf_inj fun i j => ?_
              fin_cases i <;> fin_cases j <;>
                simp [f7, mk7, adjG2, hNu_eq, hwN, hxN, hyN, hzN, hx'N, hy'N,
                  hwu, hwu.symm, hxu.ne, hxu.ne.symm, hyu.ne, hyu.ne.symm, hzu.ne, hzu.ne.symm,
                  hxw, hxw.symm, hyw, hyw.symm, hzw, hzw.symm, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm,
                  hx'y', hx'y'.symm, hx'w, hx'w.symm, hy'w, hy'w.symm, hx'_4.1, hx'_4.1.symm, hx'_4.2.1, hx'_4.2.1.symm,
                  hx'_4.2.2.1, hx'_4.2.2.1.symm, hx'_4.2.2.2, hx'_4.2.2.2.symm, hy'_4.1, hy'_4.1.symm,
                  hy'_4.2.1, hy'_4.2.1.symm, hy'_4.2.2.1, hy'_4.2.2.1.symm, hy'_4.2.2.2, hy'_4.2.2.2.symm]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            right; left
            rcases hw_in with rfl | rfl | rfl
            · exact hmk_G2 hbc_ne hab_ne.symm hac_ne.symm hb'c' ha'b'.symm ha'c'.symm hbu hcu hau hbw hcw haw
                (by rw [huN]; ext t; simp; tauto) hbN hcN haN
                (by intro h; apply hb'_out; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
                (by intro h; apply hc'_out; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
            · exact hmk_G2 hac_ne hab_ne hbc_ne.symm ha'c' ha'b' hb'c'.symm hau hcu hbu haw hcw hbw
                (by rw [huN]; ext t; simp; tauto) haN hcN hbN
                (by intro h; apply ha'_out; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
                (by intro h; apply hc'_out; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)
            · exact hmk_G2 hab_ne hac_ne hbc_ne ha'b' ha'c' hb'c' hau hbu hcu haw hbw hcw huN haN hbN hcN ha'_out hb'_out

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightEdge7
