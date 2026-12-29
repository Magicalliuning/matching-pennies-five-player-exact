import SupportPair
import SignedPair

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis} {i j : Player}

def Good (p : Bias) (t : Tab) (d : Axis) : Prop :=
  ∃ a : I, ∀ b, winMass t b p ≤ prob a b * avg p (raw t b d.valᶜ)

lemma of_isolated (ht : Least p t (value 7) w) (hi : Isolated p d) : Good p t d := by
  obtain ⟨i,hid⟩ := Finset.card_pos.mp (show 0<d.val.card by rw [d.property];decide)
  have hd : Decodes t p d := by
    apply ht.leaf (i:=i)
    intro e he hie
    by_contra hn
    exact Finset.disjoint_left.mp (hi.2 e he (Ne.symm hn)) hid hie
  refine ⟨p d,fun b => ?_⟩
  have hg : Gate t p b d.val (lamp d b) := by
    refine ⟨(lamp_uses _ _).weaken (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _⟩)),
      fun z => (lamp_range _ _ z).1,?_⟩
    intro z hz hu
    simp [lamp,hd b z ⟨hz,hu⟩]
  rw [←lamp_mass]
  exact hg.first

lemma low (ht : Least p t (value 7) w) (hg : Good p t d) (hi : i∈d.val) :
    i∈short p := by
  obtain ⟨a,ha⟩ := hg
  by_contra hh
  have he : Internal p i := by rw [short_mem] at hh;unfold Internal;omega
  have hl : value 7 ≤ min ((a:ℝ)*avg p (raw t true d.valᶜ))
      ((1-(a:ℝ))*avg p (raw t false d.valᶜ)) :=
    le_min (ht.balancedH.ge.trans (ha true)) (ht.balancedT.ge.trans (ha false))
  exact (strict ht he hi a).not_ge hl

theorem good_iff (ht : Least p t (value 7) w) (hw : WideCuts p) :
    Good p t d ↔ Isolated p d := by
  refine ⟨fun hg => ?_,of_isolated ht⟩
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp d.property
  have hi : i∈d.val := by simp [he]
  have hj : j∈d.val := by simp [he]
  have hu := low ht hg hi
  have hv := low ht hg hj
  have hh := single_short hw hu hv hij
  have hd : d∈live p := by rw [spoke_only hij hi hj];exact hh.2
  have hl : Decodes t p d := by
    apply ht.leaf (i:=i)
    intro e h h'
    by_contra hn
    have hr : 1 < (ports p i).card := Finset.one_lt_card.mpr
      ⟨e,Finset.mem_filter.mpr ⟨h,h'⟩,d,Finset.mem_filter.mpr ⟨hd,hi⟩,hn⟩
    have hs := short_mem.mp hu
    omega
  exact hl.isolated ht

lemma relation (p : Bias) (t : Tab) (hij : i≠j) (hi : i∈d.val) (hj : j∈d.val) :
    SignedPair.passes p t d.valᶜ i j ↔ Good p t d := by
  have h0 : d.val={i,j} := by rw [spoke_only hij hi hj]; simp [spoke,hij]
  have hu : insert i (insert j d.valᶜ)=Finset.univ := by
    have hv := Finset.union_compl d.val
    rw [h0] at hv ⊢
    simpa [Finset.insert_union,Finset.singleton_union] using hv
  rw [SignedPair.passes_iff p t hij (by simp [hi]) (by simp [hj]),hu]
  rfl

theorem signed_iff (ht : Least p t (value 7) w) (hw : WideCuts p)
    (hij : i≠j) (hi : i∈d.val) (hj : j∈d.val) :
    SignedPair.passes p t d.valᶜ i j ↔ Isolated p d :=
  (relation p t hij hi hj).trans (good_iff ht hw)

def Strict (p : Bias) (t : Tab) :=
  ∀ d : Axis, ∀ i∈d.val, ∀ j∈d.val, i≠j →
    (SignedPair.passes p t d.valᶜ i j ↔ Isolated p d)

theorem screen (ht : Least p t (value 7) w) (hw : WideCuts p) : Strict p t :=
  fun _ _ hi _ hj hne => signed_iff ht hw hne hi hj

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
