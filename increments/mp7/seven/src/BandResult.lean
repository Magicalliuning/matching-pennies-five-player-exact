import BandAssembly
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w j : ℝ}

theorem BandProof.ordered (H : Live p t r b) (ht : Least p t (value 7) w)
    (ho : prob (p r.d) b≤prob (p r.f) b)
    (hx : Band (prob (p r.d) b)) (hy : Band (prob (p r.f) b))
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  by_contra! hn
  have ha := ht.low_required hj he hn r b H ho hx hy
  obtain ⟨s,h,k,S⟩ := OneHigh.State.build H ht ho
  obtain ⟨τ,hτ,R⟩ := Rebalance.from_game H ht hj he hn S
  obtain ⟨_,e⟩ := S.entry
  have hs := (H.interval ht hj he hn S.base e ho).2
  exact BandProof.large_mode S hx hy hs hτ R ha

/-- Only the two forced-colour probabilities need to be in the band.
The bias of the third edge and the two conditional gates are unrestricted. -/
theorem BandProof.bound (H : Live p t r b) (ht : Least p t (value 7) w)
    (hx : Band (prob (p r.d) b)) (hy : Band (prob (p r.f) b))
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    value 7 ≤ headScore 2 j (pairBias j) := by
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with ho|ho
  · exact ordered H ht ho hx hy hj he
  obtain ⟨q,hq,hd,hf⟩ := H.flip
  exact ordered hq ht (by rwa [hd,hf]) (by rwa [hd]) (by rwa [hf]) hj he

def AvoidBox (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b →
    ¬ (Band (prob (p r.d) b) ∧ Band (prob (p r.f) b))

theorem Least.avoid_box (ht : Least p t (value 7) w)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) : AvoidBox p t :=
  fun _ _ H hxy => hv.not_ge (BandProof.bound H ht hxy.1 hxy.2 hj he)

theorem seven_box_iff (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (m w : ℝ), CoreCases p t m w →
        ColorTips p t → NarrowTips p t m → HardTips p t → TallTip p t →
          UnequalTips p t → ScreenedTips p t → AvoidBox p t →
            m ≤ j^3 * (2*j^2/(1+j))^2 := by
  constructor
  · exact fun hall p t m w h h' hn hh hu he' hs _ =>
      (seven_screened_iff hj he).mp hall p t m w h h' hn hh hu he' hs
  intro hall
  have hv : value 7 ≤ headScore 2 j (pairBias j) := by
    by_contra! hn
    obtain ⟨p,t,w,h⟩ := least_exists
    exact hn.not_ge (hall p t _ w (h.core_cases hj he hn) (remaining_tip h hj he hn)
      (h.narrow hj he hn) (h.hard_tips hj he hn) (h.tall_tip hj he hn)
      (h.unequal_tip hj he hn) (h.screened hj he hn) (h.avoid_box hj he hn))
  apply (seven_iff hj he).mpr
  exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
