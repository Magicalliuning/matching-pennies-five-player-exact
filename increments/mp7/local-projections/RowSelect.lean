import RowBook

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
variable {ι : Type} {d : ℕ} {H T : Roll ι → Prop} {v : Fin d → ι}

theorem test_mono {h g : ℕ} (hs : h &&& g = h) (i : ℕ) (hi : h.testBit i=true) :
    g.testBit i=true := by
  have h1 := congrArg (fun n : ℕ => n.testBit i) hs
  simpa only [Nat.testBit_and,hi,Bool.true_and] using h1

theorem lookup {h g : ℕ} (hd : d=2 ∨ d=3 ∨ d=4) (hh : h∈pool d) (hg : g∈pool d)
    (hs : sharp d h g=true) :
    ∃ r∈book d, h &&& r.1 = h ∧ g &&& r.2 = r.2 ∧
      ∀ i : Fin d, colour d r.1 r.2 i.val = colour d h g i.val := by
  have ha := List.all_eq_true.mp (rowOK_all d hd) h hh
  have hb := List.all_eq_true.mp ha g hg
  rw [if_pos hs] at hb
  obtain ⟨r,hr,hc⟩ := List.any_eq_true.mp hb
  simp only [dominates,Bool.and_eq_true,beq_iff_eq] at hc
  exact ⟨r,hr,hc.1.1,hc.1.2,fun i =>
    beq_iff_eq.mp (List.all_eq_true.mp hc.2 i.val (List.mem_range.mpr i.isLt))⟩

structure Covers (H T : Roll ι → Prop) (v : Fin d → ι) (r : Entry) : Prop where
  heads : ∀ x, H x → r.1.testBit (key (x ∘ v))=true
  tails : ∀ y, T y → r.2.testBit (key (y ∘ v))=false
  data : ∀ i : Fin d, colour d r.1 r.2 i.val = label H T (v i)

/-- A common list of local certificates for every choice of positive supports.
Only the incidence list at the current vertex enters. -/
theorem select (hd : d=2 ∨ d=3 ∨ d=4)
    (ho : Oriented H T v) (ht : Tight H T v) :
    ∃ r∈book d, Covers H T v r := by
  obtain ⟨he,he'⟩ := essential_both (separated ho) (variation ht)
  obtain ⟨h,hh,h1⟩ := encode hd up_rising he
  obtain ⟨g,hg,h2⟩ := encode hd deny_rising he'
  obtain ⟨r,hr,hu,hv,hc⟩ := lookup hd hh hg (sharp_valid h1 h2 (pool_lt hh hd)
    (by omega) (separated ho) (variation ht))
  refine ⟨r,hr,?_,?_,?_⟩
  · intro x hx
    exact test_mono hu _ ((h1 _).trans (up_win hx))
  · intro y hy
    apply Bool.eq_false_iff.mpr
    intro h0
    rw [Nat.and_comm] at hv
    have eq := test_mono hv _ h0
    rw [h2,deny_win hy] at eq
    contradiction
  intro i
  exact (hc i).trans ((colour_eq h1 h2 hd i).trans (agreement H T v i))

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Profile
