import TwoHighExact
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

open Channel Opposition
variable {p : Bias} {t : Tab} {w k : ℝ}

def HardTips (p : Bias) (t : Tab) :=
  ∀ r b, Live p t r b →
    ((4≤(ports p r.j).card ∧ v r t p b b < Solo.back t p b r.teamᶜ) ∨
     (4≤(ports p r.i).card ∧ u r t p b b < Solo.back t p b r.teamᶜ)) ∧
    (SingleFree p t r.j r.e → Many p t r b) ∧
    (v r t p b (!b)=0 → Many p t r b) ∧
    (∀ d, Clashes p t r b d → ∃ z, Wins t p b z ∧ z r.e=(!b) ∧ z d=(!b)) ∧
    ((ports p r.j).card≤3 → ∃ d, d≠r.e ∧ d≠r.f ∧ Free p t d ∧ ports p r.j={r.e,r.f,d})

theorem Least.hard_tips (ht : Least p t (value 7) w) (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k)
    (hv : headScore 2 k (pairBias k)<value 7) : HardTips p t := by
  intro r b h
  exact ⟨TwoHigh.neighbor h ht hk he hv,single_many h ht,zero_many h ht,
    fun _ ⟨hd,hf,_,ha⟩ => ha.escape h ht hd hf,Opposition.third h ht⟩

theorem seven_hard_tips_iff (hx : k ∈ Set.Ioo (0:ℝ) 1) (he : rootEq k) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → m ≤ k^3 * (2*k^2/(1+k))^2 := by
  constructor
  · exact fun hall p t m w h h' hn _ => (seven_narrow_iff hx he).mp hall p t m w h h' hn
  intro hall
  have hv : value 7 ≤ headScore 2 k (pairBias k) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hx he hn) (remaining_tip h hx he hn)
      (h.narrow hx he hn) (h.hard_tips hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
