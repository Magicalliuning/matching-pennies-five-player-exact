import PorchEnd
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {w x : ℝ} {i j k : Player}
namespace Wire

def ColorTips (p : Bias) (t : Tab) :=
  ∀ r : Triangle, Tip p r.k r.i r.j → r.d∈live p → r.f∈live p →
    Free p t r.e ∧ ∃ b, Forces t p r.d b ∧ Forces t p r.f b

theorem remaining_tip (ht : Least p t (value 7) w)
    (hx : x∈Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x) < value 7) : ColorTips p t := by
  intro r hk hd hf
  have hc : CrossPair t p r.d r.f := by
    apply cross_of_local ht.admissible (i:=r.k)
    intro d hl hi
    have hu := hk.sides hl hi
    rw [spoke_symm r.jk] at hu
    exact hu
  have h0 : ¬Disjoint r.d.val r.f.val := Finset.not_disjoint_iff.mpr
    ⟨r.k,by rw [r.edges.1];simp,by rw [r.edges.2.2];simp⟩
  obtain ⟨b,h1,h2⟩ := hc.common ht hd hf r.distinct.2.2.symm h0
  have hl : r.e∈live p := by
    by_contra hn
    exact Solo.OpenTip.impossible (r:=r) ⟨hk,hd,hf,hn⟩ ht
  refine ⟨⟨hl,?_⟩,b,h1,h2⟩
  intro c ha
  by_cases hh : c=b
  · subst c
    exact hv.not_ge (Porch.Full.bound (r:=r) ⟨hk,hd,hl,hf,h1,ha,h2⟩ ht hx he)
  have hu : b=(!c) := by cases c <;> cases b <;> simp at hh ⊢
  obtain ⟨v,hv',hn⟩ := forced_endpoint ht hl ha
  rw [r.edges.2.1,Finset.mem_insert,Finset.mem_singleton] at hv'
  rw [hu] at h1 h2
  rcases hv' with e|e
  · subst v
    exact hn _ (Finset.mem_filter.mpr ⟨hd,by rw [r.edges.1];simp⟩) r.distinct.1 h1
  subst v
  exact hn _ (Finset.mem_filter.mpr ⟨hf,by rw [r.edges.2.2];simp⟩) r.distinct.2.1.symm h2

theorem tip_channel (h : ColorTips p t) (hi : (ports p i).card=2)
    (hj : Link p i j) (hk : Link p i k) (hne : j≠k) :
    Free p t (spoke j k) := by
  obtain ⟨l,hl,hjl,hh⟩ := second_neighbor hj hi
  have hkl : k=l := (hh k hk).resolve_left hne.symm
  subst k
  exact (h ⟨j,l,i,hjl,hl.1.symm,hj.1⟩ hh hj.2 hl.flip.2).1

end Wire

theorem seven_channel_iff (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), CoreCases p t v w →
        ColorTips p t → v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w h _ => (seven_core_iff hx he).mp hall p t v w h
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hx he hn) (remaining_tip h hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
