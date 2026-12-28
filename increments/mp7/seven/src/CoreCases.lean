import TipHigh
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w x : ℝ}

structure CoreCases (p : Bias) (t : Tab) (v w : ℝ) : Prop where
  old : FreeCases p t v w
  hits : Adjacent p t
  separated : SeparatedTips p
  closed : ClosedTips p
  wide : WideCuts p
  small : ∀ S, Apart p S → S.card ≤ 3
  weight : ∀ (q : Bias) (u : Tab) (b : Bool) (S : Team), S.card=4 →
    ∃ r ∈ Set.Icc (0:ℝ) 1, avg q (Pool.best r (block u q b S) (block u q (!b) S)) ≤ v
  degree : 8 ≤ (live p).card
  large : short p=∅ → 10 ≤ (live p).card

theorem Least.core_cases (ht : Least p t (value 7) w)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x)<value 7) : CoreCases p t (value 7) w := by
  have hs := split_tips ht hx he hv
  have hc := wide_cuts ht hx he hv
  have hd := closed_tips ht
  exact ⟨ht.free_cases hx he hv,adjacent_of_high ht hx he hv,hs,hd,hc,fun _ h => apart_small ht h,
    fun q u b _ h => Pool.four q u b h,(edge_floor ht hs hc).1,many_edges ht hc hs hd⟩

theorem seven_core_iff (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), CoreCases p t v w →
        v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w h =>
      (seven_closed_tips_iff hx he).mp hall p t v w h.old h.hits h.separated h.closed
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
