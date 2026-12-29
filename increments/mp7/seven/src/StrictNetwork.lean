import StrictPass
import SignedPeel

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis}

theorem unique (ht : Least p t (value 7) w) (hw : WideCuts p) (hd : Good p t d)
    (he : Good p t e) : d=e := by
  have small (a : Axis) (ha : Good p t a) : a.val=short p := by
    apply Finset.eq_of_subset_of_card_le (fun i hi => low ht ha hi)
    rw [a.property]
    exact short_count hw
  exact Subtype.ext ((small d hd).trans (small e he).symm)

lemma terminal (h : Strict p t) (hn : ∀ d, ¬ Isolated p d) :
    SignedPair.terminal p t Finset.univ := by
  intro i j A hij hi hj he hh
  let d : Axis := ⟨{i,j},by simp [hij]⟩
  have hA : d.valᶜ=A := by
    ext a
    have hu : a∈insert i (insert j A) := by rw [←he];exact Finset.mem_univ _
    simp only [d,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hu ⊢
    constructor
    · rintro ⟨h1,h2⟩
      exact (hu.resolve_left h1).resolve_left h2
    intro ha
    exact ⟨fun h0 => hi (h0 ▸ ha),fun h0 => hj (h0 ▸ ha)⟩
  apply hn d
  apply (h d i (by simp [d]) j (by simp [d]) hij).mp
  rwa [hA]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.StrictPair

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ}

def StrictCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧ Clash.Guards p (table g) ∧
    TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    headScore 2 j (pairBias j)<headPoly p (table g)

theorem strict_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    StrictCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hn,_,_,_,_,_,hg⟩
    exact lift ⟨p,g,w,hn.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  have h0 : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  refine ⟨p,g,w,?_⟩
  rw [hg,H.balancedH]
  exact ⟨screened H hj he hv,(Pool.allCuts_iff h0).mpr (Pool.necessary p t),arms H,Clash.guards H,TipPair.bounds H,StrictPair.screen H (wide_cuts H hj he hv),hv⟩

theorem seven_strict_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ StrictCounter j := by
  rw [seven_pair_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(strict_iff hj he).mpr ((pair_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(pair_iff hj he).mpr ((strict_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
