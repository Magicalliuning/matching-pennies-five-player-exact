import WingPrices
import MajorityCount

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {S : Team} {b : Bool} {v : ℝ}

def Checks (p : Bias) (t : Tab) (v : ℝ) :=
  ∀ S : Team, S.card=4 → ∀ b : Bool,
    Ladder p (block t p b S) (block t p (!b) S) v

theorem pooled (p : Bias) (t : Tab) (hS : S.card=4) (b : Bool) (f : Gate)
    (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) (z : ℝ) (hz : z∈Set.Icc (0:ℝ) 1) :
    min (s^2*z*good p (block t p b S) f)
      (shade (avg p (block t p (!b) S)) (good p (block t p (!b) S) f) s z) ≤ value 7 := by
  obtain ⟨r,hr⟩ := triangle_of_card (show Sᶜ.card=3 by rw [Finset.card_compl,hS];rfl)
  have he : S=r.teamᶜ := by rw [←hr,compl_compl]
  rw [he]
  let X : I := ⟨s,hs⟩
  let Y : I := ⟨z,hz⟩
  have hh : min (Extra.outcome (rally r t b f) (retune r p b X Y) p b)
      (Extra.outcome (rally r t b f) (retune r p b X Y) p (!b)) ≤ value 7 := by
    have hu := ceiling (rally r t b f) (retune r p b X Y) p (rally_ok _ _ _ _)
    cases b
    · rw [min_comm];exact hu
    · exact hu
  have ht : avg p (block t p (!b) r.teamᶜ)=avg p (raw t (!b) r.teamᶜ) := patch_avg _ _ _
  rw [on_column,off_column] at hh
  rw [ht]
  exact hh

theorem necessary (p : Bias) (t : Tab) : Checks p t (value 7) := by
  intro S hS b
  have hv := lt_trans (by norm_num [Vlo] : 0<Vlo) lower_numeric
  exact (ladder_iff hv (fun x => (block_range _ _ _ _ x).1)
    (fun x => (block_range _ _ _ _ x).1)).mpr (pooled p t hS b)

theorem improve (hv : 0<v) (h : ¬ Checks p t v) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧ v<min (probAllHeads f) (probAllTails f) := by
  have h1 : v<value 7 := by
    by_contra! hu
    apply h
    intro U hU c
    apply (ladder_iff hv (fun x => (block_range _ _ _ _ x).1)
      (fun x => (block_range _ _ _ _ x).1)).mpr
    intro f s hs z hz
    exact (pooled p t hU c f s hs z hz).trans hu
  obtain ⟨q,u,_,hu⟩ := least_exists
  refine ⟨bprofile q u,bprofile_meas q u,?_⟩
  rwa [head_eq,tail_eq,hu.balancedH,hu.balancedT,min_self]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section

def WingCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.Checks p (table g) (headPoly p (table g)) ∧
    headScore 2 j (pairBias j)<headPoly p (table g)

theorem wing_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    WingCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hN,_,hg⟩
    exact lift ⟨p,g,w,hN.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  refine ⟨p,g,w,?_⟩
  rw [hg,H.balancedH]
  exact ⟨screened H hj he hv,Pool.necessary p t,hv⟩

theorem seven_wing_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ WingCounter j := by
  rw [seven_screen_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(wing_iff hj he).mpr ((screen_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(screen_iff hj he).mpr ((wing_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
