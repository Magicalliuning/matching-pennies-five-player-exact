import GateSlope
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Channel
variable {p : Bias} {t : Tab} {w k : ℝ}

def NarrowTips (p : Bias) (t : Tab) (M : ℝ) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    x≤y → ∃ s d g α β,
      Entries r t p b x y d ∧ Direction r t p b x y s g α β ∧
      31/100<s ∧ s<1 ∧ 0<α ∧ 0<β ∧ (α+β-1)^2<4*α*β ∧
      u r t p b (!b) < u r t p b b ∧ v r t p b (!b) < v r t p b b ∧
      ∀ (i j z : ℝ), i∈Set.Ioo (0:ℝ) 1 → j∈Set.Ioo (0:ℝ) 1 → z∈Set.Ioo (0:ℝ) 1 →
        M ≤ i*j*z*a r t p b b →
          Porch.part (Solo.back t p b r.teamᶜ) (u r t p b b) (v r t p b b) i j z < M

theorem Least.narrow (ht : Least p t (value 7) w) (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k)
    (hv : headScore 2 k (pairBias k)<value 7) : NarrowTips p t (value 7) := by
  intro r b h
  dsimp only
  intro ho
  obtain ⟨w',ht',h'⟩ := h.replace ht
  have e := entries ht.admissible h' ht'
  obtain ⟨s,H⟩ := e.booking (h'.strict ht')
  obtain ⟨g,α,β,hd⟩ := h.direction ht H e
  obtain ⟨hs,hs'⟩ := h.interval ht hk he hv H e ho
  obtain ⟨hα,hβ,h1⟩ := hd.strict
  exact ⟨s,_,g,α,β,e,hd,hs,hs',hα,hβ,h1,hd.both.1,hd.both.2,
    fun _ _ _ => h.test ht hk he hv⟩

theorem seven_narrow_iff (hx : k ∈ Set.Ioo (0:ℝ) 1) (he : rootEq k) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → m ≤ k^3 * (2*k^2/(1+k))^2 := by
  constructor
  · exact fun hall p t m w h h' _ => (seven_channel_iff hx he).mp hall p t m w h h'
  intro hall
  have hv : value 7 ≤ headScore 2 k (pairBias k) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hx he hn) (remaining_tip h hx he hn)
      (h.narrow hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
