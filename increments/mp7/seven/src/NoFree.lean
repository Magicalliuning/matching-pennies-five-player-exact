import WingProof
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {b : Bool} {i j : Player} {S : Team}

def NoFree (p : Bias) (t : Tab) : Prop :=
  ∀ a ∈ live p, Forces t p a true ∨ Forces t p a false

lemma NoFree.plain (h : NoFree p t) (ht : Least p t (value 7) w) (i : Player) :
    Plain p t i true ∨ Plain p t i false := by
  by_contra hn
  obtain ⟨h1,h2⟩ := not_or.mp hn
  unfold Plain at h1 h2
  push Not at h1 h2
  obtain ⟨d,hd,hu⟩ := h1
  obtain ⟨e,he,hv⟩ := h2
  obtain ⟨hd,hi⟩ := Finset.mem_filter.mp hd
  obtain ⟨he,hj⟩ := Finset.mem_filter.mp he
  obtain ⟨x,y,hx,hy,_,ha⟩ := ht.alone hd hi
  obtain ⟨u,v,hs,hr,_,hb⟩ := ht.alone he hj
  obtain ⟨a,h0,hj',h3,h4⟩ := hs.hit hy ht.admissible i
  rcases h a h0 with hh|hh
  · have had : a≠d := fun heq => hu (heq ▸ hh)
    exact ha a h0 hj' had ⟨hh x hx,h4⟩
  · have hae : a≠e := fun heq => hv (heq ▸ hh)
    exact hb a h0 hj' hae ⟨h3,hh v hr⟩

open Classical in
def zone (p : Bias) (t : Tab) (b : Bool) : Team :=
  Finset.univ.filter fun i => ∃ d ∈ ports p i, ¬Forces t p d (!b)

lemma mem_zone : i ∈ zone p t b ↔ ∃ d ∈ ports p i, ¬Forces t p d (!b) := by
  classical
  simp only [zone,Finset.mem_filter,Finset.mem_univ,true_and]

lemma NoFree.at_zone (h : NoFree p t) (ht : Least p t (value 7) w)
    (hi : i ∈ zone p t b) : Plain p t i b := by
  obtain ⟨d,hd,hn⟩ := mem_zone.mp hi
  rcases h.plain ht i with hu|hu <;> cases b
  · exact (hn (hu d hd)).elim
  · exact hu
  · exact hu
  · exact (hn (hu d hd)).elim

lemma NoFree.zone_closed (h : NoFree p t) (ht : Least p t (value 7) w)
    (b : Bool) : Closed p (zone p t b) := by
  intro d hd i hi hdi j hj
  have hu := h.at_zone ht hi d (Finset.mem_filter.mpr ⟨hd,hdi⟩)
  refine mem_zone.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hj⟩,?_⟩
  obtain ⟨e,he,hn⟩ := mem_zone.mp hi
  by_cases hde : d=e
  · exact hde.symm ▸ hn
  obtain ⟨he,hie⟩ := Finset.mem_filter.mp he
  exact not_both ht he hde (fun h0 => Finset.disjoint_left.mp h0 hdi hie) hu

lemma NoFree.zone_large (h : NoFree p t) (ht : Least p t (value 7) w)
    (hn : ¬Uniform p t (!b)) : 3 ≤ (zone p t b).card := by
  unfold Uniform at hn
  push Not at hn
  obtain ⟨d,hd,hf⟩ := hn
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp d.property
  have hsub : d.val ⊆ zone p t b :=
    fun _ h0 => mem_zone.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,h0⟩,hf⟩
  have hi : i ∈ d.val := by rw [he];simp
  have had : ∃ e ∈ live p, i ∈ e.val ∧ e≠d := by
    by_contra! hh
    exact hf (ht.leaf (i:=i) hh (!b))
  obtain ⟨e,he',hi',hne⟩ := had
  have hsub' := h.zone_closed ht b e he' i (hsub hi) hi'
  have heq := common_three hne hi' hi
  exact heq ▸ Finset.card_le_card (Finset.union_subset hsub' hsub)

lemma NoFree.no_overlap (h : NoFree p t) (ht : Least p t (value 7) w) :
    Disjoint (zone p t true) (zone p t false) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨d,hd,hn⟩ := mem_zone.mp hj
  exact hn (h.at_zone ht hi d hd)

lemma triangle_of_card (hc : S.card=3) : ∃ r : Triangle, S=r.team := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<S.card)
  obtain ⟨j,k,hjk,he⟩ := Finset.card_eq_two.mp (show (S.erase i).card=2 by
    rw [Finset.card_erase_of_mem hi,hc])
  have hj : j ∈ S.erase i := by rw [he];simp
  have hk : k ∈ S.erase i := by rw [he];simp
  let r : Triangle := ⟨i,j,k,(Finset.mem_erase.mp hj).1.symm,hjk,(Finset.mem_erase.mp hk).1⟩
  exact ⟨r,three_of r hc hi (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hk).2⟩

theorem NoFree.covers (h : NoFree p t) (ht : Least p t (value 7) w) :
    ∃ r : Triangle, r.Covers t p := by
  by_cases ha : Uniform p t true
  · exact ha.covers ht
  by_cases hb : Uniform p t false
  · exact hb.covers ht
  have h1 := h.zone_large (b:=false) ht ha
  have h2 := h.zone_large (b:=true) ht hb
  have hh := Finset.card_le_univ (zone p t true ∪ zone p t false)
  rw [Finset.card_union_of_disjoint (h.no_overlap ht)] at hh
  change (zone p t true).card+(zone p t false).card ≤ 7 at hh
  obtain ⟨c,hc⟩ : ∃ c : Bool, (zone p t c).card=3 := by
    rcases (show (zone p t true).card=3 ∨ (zone p t false).card=3 by omega) with he|he
    · exact ⟨true,he⟩
    · exact ⟨false,he⟩
  obtain ⟨r,hr⟩ := triangle_of_card hc
  exact ⟨r,Triangle.covers_of_closed ht.admissible (hr ▸ h.zone_closed ht c)⟩

theorem NoFree.bound (h : NoFree p t) (ht : Least p t (value 7) w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨r,hr⟩ := h.covers ht
  exact hr.bound ht hx he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
