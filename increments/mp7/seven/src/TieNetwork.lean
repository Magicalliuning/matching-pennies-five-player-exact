import TieCheck

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {v : ℝ} {F G : Kernel}

theorem finite_all (hv : 0<v) (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x) :
    Ties.FiniteTests p F G v ↔ ∀ f : Gate, ∀ s∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1,
      min (s^2*z*good p F f) (shade (avg p G) (good p G f) s z) ≤ v :=
  (Ties.finite_iff hv hF hG).trans (ladder_iff hv hF hG)

def AllCuts (p : Bias) (t : Tab) (v : ℝ) :=
  ∀ S : Team, S.card=4 → ∀ b : Bool,
    Ties.FiniteTests p (block t p b S) (block t p (!b) S) v

theorem allCuts_iff (hv : 0<v) : AllCuts p t v ↔ Checks p t v := by
  unfold AllCuts Checks
  exact forall_congr' fun S => forall_congr' fun _ => forall_congr' fun b =>
    Ties.finite_iff hv (fun x => (block_range t p b S x).1) (fun x => (block_range t p (!b) S x).1)

theorem failed (hv : 0<v) (h : ¬ AllCuts p t v) :
    ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧ v<min (probAllHeads f) (probAllTails f) :=
  improve hv (fun hh => h ((allCuts_iff hv).mpr hh))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section

def CutCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧
    headScore 2 j (pairBias j)<headPoly p (table g)

theorem cut_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    CutCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  rw [←wing_iff hj he]
  have h0 : 0<headScore 2 j (pairBias j) := by
    have h1 := hj.1
    unfold headScore pairBias
    positivity
  constructor
  · rintro ⟨p,g,w,hn,hc,hg⟩
    exact ⟨p,g,w,hn,(Pool.allCuts_iff (h0.trans hg)).mp hc,hg⟩
  rintro ⟨p,g,w,hn,hc,hg⟩
  exact ⟨p,g,w,hn,(Pool.allCuts_iff (h0.trans hg)).mpr hc,hg⟩

theorem seven_cut_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ CutCounter j := by
  rw [seven_wing_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(cut_iff hj he).mpr ((wing_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(wing_iff hj he).mpr ((cut_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
