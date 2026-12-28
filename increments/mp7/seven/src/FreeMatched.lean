import PairRequests
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
namespace Wire
variable {p : Bias} {t : Tab} {w : ℝ}

namespace Layout
variable (s : Layout p t)

lemma back_cond (h : Least p t (value 7) w) (x : Roll) (hx : 0 < mass p x) :
    avg p (fun y => win t (!s.b) (patch s.A y x)) ≤
    avg s.reduced (fun y => win s.finalTable (!s.b) (patch s.A y x)) := by
  by_cases hs : Meets (!s.b) s.A s.X x
  · have h0 : avg p (fun y => win t (!s.b) (patch s.A y x)) ≤
        probSet p (!s.b) (s.B ∪ s.request x) := by
      rw [←stamp_avg]
      apply avg_support_le
      intro y hy
      rcases le_or_gt (win t (!s.b) (patch s.A y x)) 0 with hw|hw
      · exact hw.trans (stamp_valid _ _ _).1
      have he := s.old_request h (x:=x) (y:=y) ⟨retain_support _ hx hy,hw⟩
      rw [stamp_one he.2]
      exact win_unit _ _ _
    refine (h0.trans (s.test_lower h (s.req_sub x))).trans ?_
    rw [←stamp_avg]
    apply avg_mono
    intro y
    by_cases hy : Idents (!s.b) (s.P ∪ s.request x) y
    · rw [stamp_one hy,s.given_request h hs hy]
    · rw [stamp_zero hy]
      exact Finset.prod_nonneg (fun _ _ => (face_range _ _).1)
  · apply le_trans _ (avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) _)
    rw [←avg_const p 0]
    apply avg_support_le
    intro y hy
    exact le_of_not_gt fun hw =>
      hs (s.old_request h (x:=x) (y:=y) ⟨retain_support _ hx hy,hw⟩).1

theorem back (h : Least p t (value 7) w) :
    winMass t (!s.b) p ≤ winMass s.finalTable (!s.b) s.reduced := by
  unfold winMass
  rw [←patch_mean_external s.A p p (win t (!s.b)) (fun _ _ => rfl),
    ←patch_mean_external s.A p s.reduced _ s.reduced_old]
  exact avg_support_le (s.back_cond h)

theorem impossible (h : Least p t (value 7) w) (s : Layout p t) : False := by
  have hh := s.front h
  have hu := s.back h
  have hf : Admissible s.finalTable := coded_adm _ _
  have hm := h.minimal s.reduced (s.fewer_live h) _ hf
  have h1 : value 7 ≤ winMass s.finalTable s.b s.reduced :=
    le_trans (show value 7 ≤ winMass t s.b p by cases s.b;exact h.balancedT.ge;exact h.balancedH.ge) hh
  have h2 : value 7 ≤ winMass s.finalTable (!s.b) s.reduced :=
    le_trans (show value 7 ≤ winMass t (!s.b) p by cases s.b;exact h.balancedH.ge;exact h.balancedT.ge) hu
  have he (b : Bool) (hx : value 7 ≤ winMass s.finalTable b s.reduced)
      (hy : value 7 ≤ winMass s.finalTable (!b) s.reduced) : False := by
    cases b
    · exact hm.not_ge (le_min hy hx)
    · exact hm.not_ge (le_min hx hy)
  exact he s.b h1 h2

end Layout

theorem match_empty (h : Least p t (value 7) w) (hm : Matched (freeSet p t)) : NoFree p t := by
  intro d hd
  by_contra! h0
  have hh : Free p t d := ⟨hd,by intro b;cases b;exact h0.2;exact h0.1⟩
  obtain ⟨s⟩ := layout_exists h hm ⟨d,free_mem.mpr hh⟩
  exact s.impossible h

theorem match_exact (h : Least p t (value 7) w) (hm : Matched (freeSet p t))
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := (match_empty h hm).bound h hx he

def Adjacent (p : Bias) (t : Tab) : Prop :=
  ∃ i d e, d≠e ∧ Free p t d ∧ Free p t e ∧ i∈d.val ∧ i∈e.val

lemma adjacent_of_high {x : ℝ} (h : Least p t (value 7) w)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x)<value 7) : Adjacent p t := by
  have hn : ¬Matched (freeSet p t) := fun hh => hv.not_ge (match_exact h hh hx he)
  unfold Matched at hn
  push Not at hn
  obtain ⟨d,hd,e,he',hne,hu⟩ := hn
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hu
  exact ⟨i,d,e,hne,free_mem.mp hd,free_mem.mp he',hi,hj⟩

end Wire

theorem seven_adjacent_iff {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), FreeCases p t v w → Wire.Adjacent p t →
        v ≤ x^3 * (2*x^2/(1+x))^2 := by
  constructor
  · exact fun hall p t v w h _ => (seven_free_iff hx he).mp hall p t v w h
  intro hall
  have hv : value 7 ≤ headScore 2 x (pairBias x) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.free_cases hx he hn) (Wire.adjacent_of_high h hx he hn))
  apply (seven_iff hx he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
