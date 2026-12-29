import StrictNetwork
import InfoGain

/-! Deletion with arbitrary changes of row and bias. Only the
shared inputs *inside* the surviving five need to be covered. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open Information SignedPair
noncomputable section
variable {p u q : Bias} {t g : Tab} {w : ℝ} {d : Axis} {i : Player} {L : Batch}

def Fits (p : Bias) (d : Axis) (q : Bias) :=
  ∃ L : Batch, Sparse.Covers L ∧ L.card < (live p).card ∧ d∈L ∧
    ∀ e∈internal d.valᶜ, e∈live q → e∈L

theorem strict_cover (ht : Least p t (value 7) w) (h : Fits p d q) (g : Tab) (a : I) :
    floorPay q g d.valᶜ 1 a < value 7 := by
  obtain ⟨L,hL,hc,hd,hl⟩ := h
  have he (j : Player) (x y : Roll) (hxy : ∀ e∈L, x e=y e)
      (ho : ∀ e∉live (Function.update q d a), x e=y e) :
      rows g q d true j x=rows g q d true j y := by
    unfold rows
    split
    · simp [lamp,hxy d hd]
    apply inside
    intro e hu
    by_cases hj : e∈live (Function.update q d a)
    · have hne : e≠d := fun h0 => excludes d (h0 ▸ hu)
      rw [mem_live,Function.update_of_ne hne] at hj
      exact hxy e (hl e hu (mem_live.mpr hj))
    exact ho e hj
  obtain ⟨v,f,ha,hs,hH,hT⟩ := Sparse.binary (Function.update q d a) (rows_valid g q d true) hL he
  rw [complement,payoff] at hT
  rw [payoff] at hH
  rw [floorPay,pow_one,pow_one]
  exact lt_of_le_of_lt (min_le_min hH hT)
    (ht.minimal v (lt_of_le_of_lt (Finset.card_le_card hs) hc) f ha)

lemma inside_fits (ht : Least p t (value 7) w) (hi : Internal p i) (hd : i∈d.val)
    (hh : ∀ e∈internal d.valᶜ, e∈live q → e∈live p) : Fits p d q := by
  refine ⟨_,cover ht hi hd,size hi d,Finset.mem_insert_self _ _,?_⟩
  intro e he hu
  have hx : i∉e.val := fun h => Finset.mem_compl.mp ((Finset.mem_filter.mp he).2 h) hd
  exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
    ⟨hh e he hu,fun h => hx (Finset.mem_filter.mp h).2⟩)

lemma five (d : Axis) : d.valᶜ.card=5 := by
  rw [Finset.card_compl,d.property]
  rfl

lemma ten (d : Axis) : (internal d.valᶜ).card≤10 := by
  have h : (internal d.valᶜ).image Subtype.val ⊆ d.valᶜ.powersetCard 2 := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,e.property⟩
  have hh := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_powersetCard,five d] at hh
  exact hh

lemma dense_fits (hd : 12≤(live p).card) (d : Axis) (q : Bias) : Fits p d q := by
  refine ⟨insert d (internal d.valᶜ),?_,?_,Finset.mem_insert_self _ _,
    fun _ h _ => Finset.mem_insert_of_mem h⟩
  · intro i
    by_cases hi : i∈d.val
    · exact ⟨d,Finset.mem_insert_self _ _,hi⟩
    obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (show 1<d.valᶜ.card by rw [five];decide) i
    refine ⟨⟨{j,i},by simp [hne]⟩,Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,?_⟩),by simp⟩
    exact Finset.insert_subset hj (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi))
  have h := Finset.card_insert_le d (internal d.valᶜ)
  have hh := ten d
  omega

lemma mono_fits (h : Fits p d u) (hu : live q ⊆ live u) : Fits p d q := by
  obtain ⟨L,h1,h2,h3,h4⟩ := h
  exact ⟨L,h1,h2,h3,fun e he hh => h4 e he (hu hh)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
