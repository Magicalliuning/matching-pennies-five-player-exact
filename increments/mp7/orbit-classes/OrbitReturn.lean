import OrbitCourse

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Layout Idx X Present Can Tuple state read assemble assembly)
open Bundles.Profile (turn twist Rows book)
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient (Refines)
noncomputable section

variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout} {R : Rows}

def Pattern (p : Bias) (t : Tab) (d : Axis) (L : Layout) (U : Tuple) :=
  ∃ (D : Frame p d L) (c : Bool) (σ : Equiv.Perm Idx) (b : Bool),
    (∀ j, L.live j=true → L.live (σ j)=true) ∧
    ∀ s x, Wins t p s x →
      read (assemble L U.rows (turn b (turn c s)))
        (twist σ b ((invert c x) ∘ D.e))=true

theorem fixed_data (ht : Least p t (value 7) w) (D : Frame p r L) (c : Bool) :
    ∃ R, Stored L R ∧ Config L (paint D t c) R ∧ Signed D t c R := by
  obtain ⟨R,hr,hc,hm⟩ := signed_extract ht D c
  refine ⟨R,hr,?_,hm⟩
  intro i
  have he : Bundles.Profile.localLabels (L.d i) (R i) =
      fun j => paint D t c (L.pos i j) := by
    funext j
    rw [paint,if_pos (D.covers i j).1]
    exact hc i j
  have hh := (Bundles.Profile.in_bucket (Or.inr (D.degree i)) (hr i)).2
  rw [he] at hh
  exact hh

theorem decoded (ht : Least p t (value 7) w) (hr : Isolated p r) : Decodes t p r := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
  apply ht.leaf (i:=i)
  intro d hd hdi
  by_contra hn
  exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi

theorem remaining_pattern {hp : Present L} {E : List Tuple} {allowed : ℕ → Bool}
    (hs : localSpec L) (hc : Covers L allowed 0 (limit L))
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (D : Frame p r L) (hcheck : ∀ k,allowed k=true → Ready L hp E k) :
    ∃ U∈E, Pattern p t r L U ∧ ¬Can L U.rows := by
  obtain ⟨V,c,ho⟩ := chosen ht hr D hs
  obtain ⟨k,hk,he,_⟩ := restricted hc ho
  obtain ⟨T,hT,hm,h1⟩ := fixed_data ht V c
  have hu := signed_cannot ht (decoded ht hr) h1
  rw [he] at hm
  obtain ⟨U,hU,σ,b,hb⟩ := (hcheck k hk T hT hm).resolve_left hu
  refine ⟨U,hU,⟨V,c,σ,b,?_,?_⟩,fun h => hu (Bundles.Masks.reuse hb h)⟩
  · intro j hj
    exact (Finset.mem_filter.mp (hb.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))).2
  intro s x hx
  exact hb.2 _ _ (h1 (turn c s) (invert c x) (side_iff.mpr hx))

theorem original_bound {v : ℝ} {E : List Tuple} {hp : Present L} {allowed : ℕ → Bool}
    (hs : localSpec L) (hc : Covers L allowed 0 (limit L))
    (hcheck : ∀ k,allowed k=true → Ready L hp E k)
    (he : ∀ (p : Bias) (t : Tab) (r : Axis), Isolated p r →
      ∀ U∈E, Pattern p t r L U → ¬Can L U.rows → min (headPoly p t) (tailPoly p t) ≤ v)
    (ht : Least p t (value 7) w) (hr : Isolated p r) (D : Frame p r L) :
    value 7 ≤ v := by
  obtain ⟨U,hU,hP,hC⟩ := remaining_pattern hs hc ht hr D hcheck
  simpa only [ht.balancedH,ht.balancedT,min_self] using he p t r hr U hU hP hC

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
