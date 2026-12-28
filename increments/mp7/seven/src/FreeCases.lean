import Projection

/-! Additional necessary conditions. No unrestricted upper bound is
assumed in the predicate on the right of seven_free_iff. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

structure FreeCases (p : Bias) (t : Tab) (v w : ℝ) : Prop where
  prev : Remaining p t v w
  small : v ≤ 3/40
  free : ∃ d, Free p t d
  uncovered : ∀ r : Triangle, ¬r.Covers t p
  alone : ∀ d ∈ live p, ∀ i ∈ d.val, AloneAt t p i d
  isolated : ∀ d, Decodes t p d → Isolated p d
  projection : ∀ z, 0 < mass p z → ∀ b i, Compatible t p b i z →
    (∀ a ∈ ports p i, Forces t p a b → z a=b) → Appears t p b i z
  mixed : ∀ d ∈ live p, (∀ i ∈ d.val, Mixed p t i ∧ Internal p i) → Free p t d
  fixed : ∀ d ∈ live p, ∀ b, Forces t p d b →
    (1-side w b)*avg p (raw t (!b) d.valᶜ)=v
  anchor : ∀ i j b, Link p i j → Plain p t i b → Plain p t j b → Internal p i →
    ∃ k, Anchor p w b i j k
  gate : ∀ (q : Bias) (b : Bool) (d : Axis) (G : Local 7), Valid G →
    (∀ i ∈ d.valᶜ, Monotone (G i)) →
    (avg p (raw t (!b) d.valᶜ)-v)*
      (joint p d.valᶜ (boosted (screen t p b d.valᶜ) (marginal q G)) * joint q d.valᶜ G) ≤
      v * avg p (raw t (!b) d.valᶜ)

theorem Least.free_cases {p : Bias} {t : Tab} {w x : ℝ} (h : Least p t (value 7) w)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x) < value 7) : FreeCases p t (value 7) w := by
  have h0 (s : Split) (b : Bool) : ¬FiltersPass t p s b := by
    intro hf
    have h1 := filters_bound hf hx he
    rw [h.balancedH,h.balancedT,min_self] at h1
    exact hv.not_ge h1
  have hs : Survives p t (value 7) w :=
    ⟨h.pair_test,h.pivots,h.curvature,h.passes,necessary_product,h0⟩
  have hf : ∃ d, Free p t d := by
    by_contra! hn
    have hu : NoFree p t := by
      intro a ha
      by_contra! hq
      exact hn a ⟨ha,by intro b;cases b;exact hq.2;exact hq.1⟩
    exact hv.not_ge (hu.bound h hx he)
  refine ⟨hs.remaining,value_72,hf,fun _ hr => hv.not_ge (hr.bound h hx he),
    fun _ hd _ hi => h.alone hd hi,fun _ hd => hd.isolated h,?_,
    fun _ hd hm => mixed_free h hd hm,fun _ hd _ hg => hg.cost hd h,
    fun _ _ _ h1 h2 h3 h4 => choose_anchor h h1 h2 h3 h4,
    fun _ _ _ _ hG hg => boost_guard _ _ _ _ _ hG hg⟩
  intro z hz b i hc hu
  refine ⟨_,expand_row h hz hc hu,?_⟩
  intro a ha
  simp [raised,ha]

theorem seven_free_iff {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), FreeCases p t v w →
        v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w hh => (seven_remaining_iff hx he).mp hall p t v w hh.prev
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.free_cases hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
