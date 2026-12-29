import ColourCover
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

def forcedOnce (p : Bias) (t : Tab) (b : Bool) :=
  forced p t b \ forced p t (!b)

lemma thin_sub {p q : Bias} (h : Thin p) (hs : live q⊆live p) : Thin q := by
  have he (i : Player) : fan q i ⊆ fan p i := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_fan.mp hj
    exact mem_fan.mpr ⟨hne,hs hj⟩
  intro i j hij
  exact (Finset.card_le_card (Finset.inter_subset_inter (he i) (he j))).trans (h _ _ hij)

lemma cover_other (ht : Least p t (value 7) w) (b : Bool) :
    Covers (prior (forcedOnce p t b)) (vertices (prior (forcedOnce p t (!b))))ᶜ := by
  intro d hd
  rw [prior_live,forcedOnce,Finset.mem_sdiff,mem_forced,mem_forced] at hd
  obtain ⟨i,hi,he⟩ := forced_endpoint ht hd.1.1 hd.1.2
  refine ⟨i,Finset.mem_compl.mpr ?_,hi⟩
  intro hu
  obtain ⟨j,hj⟩ := mem_vertices.mp hu
  obtain ⟨hne,hf⟩ := mem_fan.mp hj
  rw [prior_live,forcedOnce,Finset.mem_sdiff,mem_forced] at hf
  have hl : Link p i j := ⟨hne,hf.1.1⟩
  by_cases eq : spoke i j=d
  · exact hd.2 (eq ▸ hf.1)
  exact he _ hl.ports eq hf.1.2

lemma count_once (ht : Least p t (value 7) w) (b : Bool) :
    Counts (vertices (prior (forcedOnce p t b))).card (forcedOnce p t b).card
      (vertices (prior (forcedOnce p t (!b)))).card := by
  have hu : live (prior (forcedOnce p t b))⊆live (prior (forced p t b)) := by
    rw [prior_live,prior_live]
    exact Finset.sdiff_subset
  have hh := counts (thin_sub (thin ht b) hu) (cover_other ht b)
  rwa [prior_live] at hh

theorem total_once (ht : Least p t (value 7) w) :
    (forcedOnce p t true).card + (forcedOnce p t false).card ≤ 10 :=
  joint (count_once ht true) (count_once ht false)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
