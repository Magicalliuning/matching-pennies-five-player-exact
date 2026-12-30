import SyncConflict
import TenWitness

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
namespace Sync
def Necessary (p : Bias) (t : Tab) :=
  ∀ d∈live p, ∀ e∈live p, d≠e → ∀ ρ : Axis → Axis, Conflict p t d e ρ

lemma necessary {p : Bias} {t : Tab} {w : ℝ} (h : Least p t (value 7) w) : Necessary p t :=
  fun _ hd _ he hne => inevitable h hd he hne

/-- It is enough to consider live bits after identifying the two chosen
coordinates. Bits outside the support cannot distinguish opposite winners. -/
def Reassign (p : Bias) (t : Tab) (d e : Axis) (ρ : Axis → Axis) :=
  ∀ x y, Wins t p true x → Wins t p false y → x d=x e → y d=y e →
    ∀ i : Player, ∃ j∈live p, j≠e ∧ i∈(ρ j).val ∧ x j≠y j

theorem blocked {p : Bias} {t : Tab} {d e : Axis} (h : Necessary p t)
    (hd : d∈live p) (he : e∈live p) (hne : d≠e) (ρ : Axis → Axis) :
    ¬Reassign p t d e ρ := by
  intro hr
  obtain ⟨x,y,i,hx,hy,h1,h2,h3⟩ := h d hd e he hne ρ
  obtain ⟨j,hj,h4,h5,h6⟩ := hr x y hx hy h1 h2 i
  exact h6 (h3 j hj h4 h5)
end Sync
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

/-- All tests use the supplied table, biases, multiplier and threshold root.
No evaluation of the optimal game value is needed to check a witness. -/
def SyncCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 10≤(live p).card ∧ Sync.Necessary p (table g) ∧
    32768*(headPoly p (table g))^4≤1 ∧ headScore 2 j (pairBias j)<headPoly p (table g)

theorem sync_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    SyncCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hn,_,_,_,_,_,_,_,_,_,hg⟩
    exact lift ⟨p,g,w,hn.1.1,hg⟩
  rintro ⟨f,hf,hh⟩
  have hv : headScore 2 j (pairBias j)<value 7 :=
    hh.trans_le (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩)
  have hn : ¬IsGreatest (groupPairsValues 2) (value 7) :=
    fun h => hv.ne ((exact_max hj he).unique h)
  obtain ⟨p,t,w,H⟩ := least_exists
  obtain ⟨g,hg⟩ := decode H.admissible
  have h0 : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  refine ⟨p,g,w,?_⟩
  rw [hg,H.balancedH]
  exact ⟨screened H hj he hv,(Pool.allCuts_iff h0).mpr (Pool.necessary p t),arms H,
    Clash.guards H,TipPair.bounds H,StrictPair.screen H (wide_cuts H hj he hv),
    TenCore.branch H hn,(ten H hn).2,Sync.necessary H,value_half,hv⟩

theorem seven_sync_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ SyncCounter j := by
  rw [seven_ten_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(sync_iff hj he).mpr ((ten_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(ten_iff hj he).mpr ((sync_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
