import TenCapacity

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
open BinaryReduction BinaryReduction.Rigidity Wire
noncomputable section

variable {p : Bias} {i j k : Player}

lemma no_self (p : Bias) (i : Player) : i∉fan p i := fun h => (mem_fan.mp h).1 rfl

lemma high_not_tip (hi : i∈high p) : i∉tips p :=
  fun h => (by have := high_mem.mp hi;have := tip_mem.mp h;omega)

namespace Conditions
variable (h : Conditions p)
include h

lemma not_tip (ht : i∉tips p) : 3≤(ports p i).card := by
  have h0 := h.minimum i
  rw [tip_mem] at ht
  omega

lemma single_impossible (hu : high p={i}) : False := by
  obtain ⟨h2,h4,he⟩ := h.single_high hu
  have hi : i∈high p := by rw [hu]; simp
  have ht := high_not_tip hi
  have hf : tips p ⊆ fan p i := by
    rw [←he]
    exact Finset.inter_subset_left
  let V := (insert i (tips p))ᶜ
  let A := (insert i (fan p i))ᶜ
  have hc : V.card=4 := by
    unfold V
    rw [Finset.card_compl,Finset.card_insert_of_notMem ht,h2]; rfl
  have ha : A.card=2 := by
    unfold A
    rw [Finset.card_compl,Finset.card_insert_of_notMem (no_self _ _),fan_card,h4];rfl
  have hu' : A⊆V := by
    intro x hx
    exact Finset.mem_compl.mpr fun h0 => Finset.mem_compl.mp hx (Finset.insert_subset_insert i hf h0)
  obtain ⟨j,hj⟩ := h.tip_exists
  obtain ⟨v,hv,hv',hjv⟩ := h.mate (show j∈satellites p i by rwa [he])
  have hvV : v∈V := Finset.mem_compl.mpr (by simp [hv.1.symm,hv'])
  have hvA : v∉A := fun hx => Finset.mem_compl.mp hx
    (Finset.mem_insert_of_mem (mem_fan.mpr hv))
  have hj' : j∈fan p v := symmetry.mp (by rw [hjv];simp)
  have hall (x) (hx : x∈A) : fan p x=V.erase x := by
    have hxv := hu' hx
    have hn : x∉tips p := fun h0 => Finset.mem_compl.mp hxv (Finset.mem_insert_of_mem h0)
    have hi' : i∉fan p x := fun h0 =>
      Finset.mem_compl.mp hx (Finset.mem_insert_of_mem (symmetry.mp h0))
    have hsub : fan p x⊆V.erase x := by
      intro y hy
      have hyn : y∉tips p := by
        intro ht'
        have hsy : y∈satellites p i := he.symm ▸ ht'
        have hyi := (satellite_iff.mp hsy).1
        have hne : i≠x := fun h0 => Finset.mem_compl.mp hx (Finset.mem_insert.mpr (.inl h0.symm))
        have hik := h.closed y i x (tip_mem.mp ht') hyi.flip (mem_fan.mp hy).flip hne
        exact hi' (mem_fan.mpr hik.flip)
      exact Finset.mem_erase.mpr ⟨(mem_fan.mp hy).1.symm,Finset.mem_compl.mpr
        (by simp [show y≠i from fun e => hi' (e ▸ hy),hyn])⟩
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hxv,hc,fan_card]
    exact h.not_tip hn
  have hvH : v∈high p := by
    have hsub : insert i (insert j A)⊆fan p v := by
      refine Finset.insert_subset (mem_fan.mpr hv.flip) (Finset.insert_subset hj' ?_)
      intro x hx
      apply symmetry.mp
      rw [hall x hx]
      exact Finset.mem_erase.mpr ⟨fun e => hvA (e.symm ▸ hx),hvV⟩
    have hiA : i∉A := by simp [A]
    have hjA : j∉A := fun hx => Finset.mem_compl.mp hx (Finset.mem_insert_of_mem (hf hj))
    have hij : i≠j := fun h0 => ht (h0.symm ▸ hj)
    have h0 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hij,hiA]),Finset.card_insert_of_notMem hjA,ha,fan_card] at h0
    exact high_mem.mpr h0
  exact hv.1 (Finset.mem_singleton.mp (hu ▸ hvH)).symm

lemma two_high : (high p).card=2 := by
  have h0 := h.high_card_le
  have h1 := Finset.card_pos.mpr h.high_exists
  by_contra! hn
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by omega : (high p).card=1)
  exact h.single_impossible hi

lemma three_tips : (tips p).card=3 := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp h.two_high
  exact (h.high_from_two (by simp [he]) (by simp [he]) hij).1

lemma high_four (hi : i∈high p) : (ports p i).card=4 := by
  obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (show 1<(high p).card by rw [h.two_high];decide) i
  exact (h.high_from_two hi hj hne.symm).2.1

end Conditions
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TenGraph
