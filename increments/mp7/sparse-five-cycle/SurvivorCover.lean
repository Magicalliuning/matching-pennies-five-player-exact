import CliqueFive

/-! Quantify how many shared dice a competing five-player part
must retain. Isolated survivors may use private bits. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair
noncomputable section
variable {p u : Bias} {t g : Tab} {w : ℝ} {d e : Axis} {L : Batch}

lemma has_neighbour (hd : d∈L) (hi : L⊆insert d (internal d.valᶜ))
    (hc : 8≤L.card) : Sparse.Covers L := by
  intro i
  by_cases h : i∈d.val
  · exact ⟨d,hd,h⟩
  by_contra! hn
  have hh : (L.erase d).image Subtype.val ⊆ (d.valᶜ.erase i).powersetCard 2 := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    have hu := (Finset.mem_filter.mp ((Finset.mem_insert.mp (hi he)).resolve_left hne)).2
    exact Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_erase.mpr
      ⟨fun heq => hn e he (heq ▸ hj),hu hj⟩,e.property⟩
  have h1 := Finset.card_le_card hh
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_compl.mpr h),five d,Finset.card_erase_of_mem hd] at h1
  change L.card-1≤6 at h1
  omega

lemma ten_exact (d : Axis) : (internal d.valᶜ).card=10 := by
  have hh : (internal d.valᶜ).image Subtype.val = d.valᶜ.powersetCard 2 := by
    ext x
    rw [Finset.mem_powersetCard]
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(Finset.mem_filter.mp he).2,e.property⟩
    rintro ⟨hs,hc⟩
    exact Finset.mem_image.mpr ⟨⟨x,hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  rw [←Finset.card_image_of_injective _ Subtype.val_injective,hh,Finset.card_powersetCard,five d]
  rfl

def shared (d : Axis) (u : Bias) := internal d.valᶜ ∩ live u

theorem fit_iff (hm : 9≤(live p).card) :
    Fits p d u ↔ (shared d u).card + 1 < (live p).card := by
  have hs : shared d u ⊆ internal d.valᶜ := Finset.inter_subset_left
  have hn : d∉shared d u := fun h => excludes d (hs h)
  constructor
  · rintro ⟨L,_,h1,h2,h3⟩
    have hh : insert d (shared d u) ⊆ L := Finset.insert_subset h2 (fun e he =>
      h3 e (hs he) (Finset.mem_inter.mp he).2)
    have hc := (Finset.card_le_card hh).trans_lt h1
    rwa [Finset.card_insert_of_notMem hn] at hc
  intro h
  by_cases h1 : 12≤(live p).card
  · exact dense_fits h1 d u
  have h2 : (shared d u).card≤(live p).card-2 := by omega
  have h3 : (live p).card-2≤(internal d.valᶜ).card := by rw [ten_exact d];omega
  obtain ⟨E,hE,hE',hc⟩ := Finset.exists_subsuperset_card_eq hs h2 h3
  have hc' : (insert d E).card=(live p).card-2+1 := by
    rw [Finset.card_insert_of_notMem (fun h0 => excludes d (hE' h0)),hc]
  refine ⟨insert d E,has_neighbour (d:=d) (Finset.mem_insert_self _ _)
    (Finset.insert_subset_insert d hE') (by omega),by omega,Finset.mem_insert_self _ _,?_⟩
  exact fun e he hl => Finset.mem_insert_of_mem (hE (Finset.mem_inter.mpr ⟨he,hl⟩))

theorem equality_size (ht : Least p t (value 7) w) (hm : 9≤(live p).card)
    (g : Tab) (a : I) (h : value 7≤floorPay u g d.valᶜ 1 a) :
    (live p).card≤(shared d u).card+1 := by
  by_contra! hh
  exact (strict_cover ht ((fit_iff hm).mpr hh) g a).not_ge h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
