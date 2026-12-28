import PetalEnd
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {i j k l : Player}

namespace Wire

lemma second_neighbor (h : Link p i j) (hi : (ports p i).card=2) :
    ∃ k, Link p i k ∧ j≠k ∧ Tip p i j k := by
  have hc : ((ports p i).erase (spoke i j)).card=1 := by
    rw [Finset.card_erase_of_mem h.ports,hi]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hc
  have hp := Finset.mem_erase.mp (show d ∈ (ports p i).erase (spoke i j) by rw [hd];simp)
  obtain ⟨k,hk,hk'⟩ := spoke_eq hp.2
  have inj {u v : Player} (hu : Link p i u) (hv : Link p i v) (he : spoke i u=spoke i v) :
      u=v := spoke_unique (by simp [nbrs,hu.1.symm]) (by simp [nbrs,hv.1.symm]) he
  refine ⟨k,hk,fun h0 => hp.1 (by rw [h0,hk']),?_⟩
  intro m hm
  by_cases hh : spoke i m=spoke i j
  · exact .inl (inj hm h hh)
  have h1 := Finset.mem_erase.mpr ⟨hh,hm.ports⟩
  rw [hd,Finset.mem_singleton] at h1
  exact .inr (inj hm hk (h1.trans hk'.symm))

lemma ends_same (ht : Least p t (value 7) w) (h : Link p i j) (hk : Link p i k)
    (hl : Link p j l) (hjk : j≠k) (hil : i≠l) (hi : Tip p i j k) (hj : Tip p j i l) :
    k=l := by
  by_contra hkl
  have h1 : spoke i k ≠ spoke i j :=
    fun he => hjk.symm (spoke_unique (by simp [nbrs,hk.1.symm]) (by simp [nbrs,h.1.symm]) he)
  have h2 : spoke i j ≠ spoke j l := by
    rw [←spoke_symm h.1]
    exact fun he => hil (spoke_unique (by simp [nbrs,h.1]) (by simp [nbrs,hl.1.symm]) he)
  have h3 : Disjoint (spoke i k).val (spoke j l).val := by
    simp [spoke,hk.1,hl.1,h.1.symm,hil.symm,hjk,Ne.symm hkl]
  have h4 (m : Player) (hm : m∉(spoke i j).val) (hu : m∉(spoke k l).val) :
      m∉(spoke i k).val ∧ m∉(spoke j l).val := by
    simp only [spoke,dif_pos h.1,dif_pos hkl,dif_pos hk.1,dif_pos hl.1,Finset.mem_insert,
      Finset.mem_singleton] at hm hu ⊢
    tauto
  let r : Arms := ⟨spoke i k,spoke i j,spoke j l,spoke k l,h1,h2,h3,h4⟩
  have ha : r.Active p := by
    refine ⟨hk.2,h.2,hl.2,Finset.not_disjoint_iff.mpr ⟨i,?_,?_⟩,
      Finset.not_disjoint_iff.mpr ⟨j,?_,?_⟩⟩ <;> simp [r,spoke,hk.1,h.1,hl.1]
  apply r.no_path ha ht
  · exact cross_of_local ht.admissible (i:=i) (fun _ h0 h1 => (hi.sides h0 h1).symm)
  · apply cross_of_local ht.admissible (i:=j)
    intro d hd hi'
    have he := hj.sides hd hi'
    rw [spoke_symm h.1] at he
    exact he

theorem two_degree_exact (ht : Least p t (value 7) w) (h : Link p i j)
    (hi : (ports p i).card=2) (hj : (ports p j).card=2)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨k,hk,hjk,ti⟩ := second_neighbor h hi
  obtain ⟨l,hl,hil,tj⟩ := second_neighbor h.flip hj
  obtain rfl := ends_same ht h hk hl hjk hil ti tj
  let r : Triangle := ⟨i,j,k,h.1,hjk,hk.1.symm⟩
  exact Petal.two_tips (r:=r) ht hk.flip.2 h.2 hl.2 ti tj hx he

def SeparatedTips (p : Bias) : Prop :=
  ∀ (i j : Player), Link p i j → (ports p i).card=2 → 3 ≤ (ports p j).card

lemma split_tips (ht : Least p t (value 7) w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x)<value 7) : SeparatedTips p := by
  intro i j h hi
  have hh := h.raise ht (by unfold Internal;omega)
  have h0 : (ports p j).card≠2 := fun hj => hv.not_ge (two_degree_exact ht h hi hj hx he)
  unfold Internal at hh
  omega
end Wire

theorem seven_separated_iff {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), FreeCases p t v w → Adjacent p t → SeparatedTips p →
        v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w h hh _ => (seven_adjacent_iff hx he).mp hall p t v w h hh
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.free_cases hx he hn)
      (adjacent_of_high h hx he hn) (split_tips h hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
