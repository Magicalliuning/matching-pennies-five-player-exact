import MaskExtract

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Eight (edge)
open Bundles.Masks (Idx Layout nine ten)
noncomputable section

def localSpec (L : Layout) :=
  (∀ i,L.d i=3 ∨ L.d i=4) ∧
    (∀ i j k,L.pos i j=L.pos i k → j=k) ∧
    (∀ i j,L.live (L.pos i j)=true ∧ i∈(wire (L.pos i j)).val) ∧
    (∀ i j,L.live j=true → i∈(wire j).val → ∃ k,L.pos i k=j)

theorem nine_spec : localSpec nine := by unfold localSpec;decide
theorem ten_spec : localSpec ten := by unfold localSpec;decide

def place (v : Fin 5 ↪ Player) (i : Idx) := Bundles.push v (wire i)

lemma place_inj (v : Fin 5 ↪ Player) : Function.Injective (place v) := by
  have hi : ∀ i j,wire i=wire j → i=j := by decide
  intro i j h
  exact hi i j (Subtype.ext (Finset.map_injective v (congrArg Subtype.val h)))

variable {r : Axis} {p : Bias} {t : Tab} {w : ℝ} {L : Layout}

lemma place_full {v : Fin 5 ↪ Player} (h : r.valᶜ=Finset.univ.image v) :
    Finset.univ.image (place v)=internal r.valᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    rw [h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [StrictPair.ten_exact,Finset.card_image_of_injective _ (place_inj v)]
  simp

theorem frame (hr : Isolated p r) (hs : localSpec L)
    (v : Fin 5 ↪ Player) (hv : r.valᶜ=Finset.univ.image v)
    (he : ∀ j,L.live j=true ↔ place v j∈live p) : Nonempty (Frame p r L) := by
  obtain ⟨hd,hi,hc,ha⟩ := hs
  have hp := place_full hv
  have hm (i j) : v i∈(place v j).val ↔ i∈(wire j).val := by
    exact Finset.mem_map' v
  refine ⟨place v,v,v.injective,(fun i => by simp [place,Bundles.push,Finset.map_eq_image]),place_inj v,?_,fun j => (he j).mp,hd,fun i _ _ => hi i _ _,?_,?_⟩
  · intro j h
    exact StrictPair.excludes r (by rw [←hp,←h];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · intro i j
    exact ⟨(hc i j).1,(hm _ _).mpr (hc i j).2⟩
  intro i d hl hj
  have hi' : v i ∉ r.val := Finset.mem_compl.mp (by rw [hv];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hne : r≠d := by rintro rfl;contradiction
  have hh : d∈internal r.valᶜ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h0 =>
    Finset.mem_compl.mpr (Finset.disjoint_right.mp (hr.2 _ hl hne) h0)⟩
  rw [←hp] at hh
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨k,hk⟩ := ha i j ((he j).mpr hl) ((hm i j).mp hj)
  exact ⟨k,congrArg (place v) hk⟩

lemma list_first {d : Axis} (hd : d∈internal r.valᶜ) :
    ∃ v : Fin 5 ↪ Player, r.valᶜ=Finset.univ.image v ∧ place v 9=d := by
  have hs := (Finset.mem_filter.mp hd).2
  have hc : (r.valᶜ \ d.val).card=3 := by
    rw [Finset.card_sdiff_of_subset hs,StrictPair.five,d.property]
  obtain ⟨x,y,_,hxy⟩ := Finset.card_eq_two.mp d.property
  obtain ⟨a,b,c,_,_,_,h3⟩ := Finset.card_eq_three.mp hc
  let v : Fin 5 → Player := ![x,y,a,b,c]
  have he : r.valᶜ=Finset.univ.image v := by
    have hfull := (Finset.union_sdiff_of_subset hs).symm
    rw [h3,hxy] at hfull
    rw [show (Finset.univ : Finset (Fin 5))={0,1,2,3,4} by decide,hfull]
    ext z
    simp [v]
    tauto
  let e : Fin 5 ↪ Player := ⟨v,Bundles.Profile.inj_five (StrictPair.five _) he⟩
  refine ⟨e,he,Subtype.ext ?_⟩
  change ({0,1} : Finset (Fin 5)).map e=d.val
  rw [hxy,Finset.map_insert,Finset.map_singleton]
  rfl

theorem frame_nine (hr : Isolated p r) {d : Axis}
    (hd : internal r.valᶜ \ StrictPair.shared r p={d}) : Nonempty (Frame p r nine) := by
  have hb (a : Axis) (ha : a∈internal r.valᶜ) : a≠d ↔ a∈live p := by
    have h1 : a=d ↔ a∉live p := by
      rw [←Finset.mem_singleton,←hd,Finset.mem_sdiff]
      simp [ha,StrictPair.shared]
    exact not_congr h1 |>.trans not_not
  have hm := Finset.mem_sdiff.mp (show d∈internal r.valᶜ \ StrictPair.shared r p by simp [hd])
  obtain ⟨v,hv,hd'⟩ := list_first hm.1
  apply frame hr nine_spec v hv
  intro j
  rw [←hb _ (by rw [←place_full hv];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)),←hd']
  change decide (j≠9)=true ↔ _
  simp [(place_inj v).eq_iff]

theorem frame_ten (hr : Isolated p r) (hd : StrictPair.shared r p=internal r.valᶜ) :
    Nonempty (Frame p r ten) := by
  obtain ⟨d,h⟩ := Finset.card_pos.mp (show 0<(internal r.valᶜ).card by rw [StrictPair.ten_exact];decide)
  obtain ⟨v,hv,_⟩ := list_first h
  refine frame hr ten_spec v hv (fun j => iff_of_true rfl ?_)
  have hh : place v j∈StrictPair.shared r p := by
    rw [hd,←place_full hv]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact (Finset.mem_inter.mp hh).2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
