import MaskReach

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Layout Idx Can Supports Present nine ten state reuse)
noncomputable section

def Hard (p : Bias) (t : Tab) (L : Layout) :=
  ∃ r : Axis, Isolated p r ∧ ∃ D : Frame p r L,
    ∃ R, Matches D t R ∧ Survives L R ∧ ¬Can L R

def Remainder (p : Bias) (t : Tab) :=
  (Wire.short p=∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    (live p).card=10 ∧ Hard p t nine ∨ (live p).card=11 ∧ Hard p t ten

theorem remainder {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : Remainder p t := by
  rcases TenCore.branch ht hn with hp|hd
  · right
    obtain ⟨r,hr,_,h0⟩ := TenCore.paired_shapes hp
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
    have hd : Decodes t p r := by
      apply ht.leaf (i:=i)
      intro d hd hdi
      by_contra hn
      exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi
    rcases h0 with ⟨h10,d,hh⟩|⟨h11,hh⟩
    · obtain ⟨D⟩ := frame_nine hr hh
      obtain ⟨U,hM,hU⟩ := possible ht hr D
      exact .inl ⟨h10,r,hr,D,U,hM,hU,cannot ht hd hM⟩
    obtain ⟨D⟩ := frame_ten hr hh
    obtain ⟨U,hM,hU⟩ := possible ht hr D
    exact .inr ⟨h11,r,hr,D,U,hM,hU,cannot ht hd hM⟩
  exact .inl hd.2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
open BinaryReduction BinaryReduction.Rigidity Wire TenCore
noncomputable section

/-- All tests use the supplied table, biases, multiplier and threshold root.
No evaluation of the optimal game value is needed to check a witness. -/
def MaskCounter (j : ℝ) :=
  ∃ (p : Bias) (g : Choices) (w : ℝ), Screen p (table g) w ∧
    Pool.AllCuts p (table g) (headPoly p (table g)) ∧ ArmConditions p (table g) ∧
    Clash.Guards p (table g) ∧ TipPair.Bounds p (table g) ∧ StrictPair.Strict p (table g) ∧
    TenCore.Branch p (table g) ∧ 10≤(live p).card ∧ Sync.Necessary p (table g) ∧
    DenseFive.Remainder p (table g) ∧
    32768*(headPoly p (table g))^4≤1 ∧ headScore 2 j (pairBias j)<headPoly p (table g)

theorem mask_iff {j : ℝ} (hj : j∈Set.Ioo (0:ℝ) 1) (he : rootEq j) :
    MaskCounter j ↔ ∃ f : Profile 7, (∀ i, Measurable (f i)) ∧
      headScore 2 j (pairBias j)<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,g,w,hn,_,_,_,_,_,_,_,_,_,_,hg⟩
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
    TenCore.branch H hn,(ten H hn).2,Sync.necessary H,DenseFive.remainder H hn,value_half,hv⟩

theorem seven_mask_iff :
    IsGreatest (groupPairsValues ((7-3)/2)) (value 7) ↔
      ¬∃ j ∈ Set.Ioo (0:ℝ) 1, rootEq j ∧ MaskCounter j := by
  rw [seven_sync_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj,he,hc⟩
    exact ⟨j,hj,he,(mask_iff hj he).mpr ((sync_iff hj he).mp hc)⟩
  rintro ⟨j,hj,he,hc⟩
  exact ⟨j,hj,he,(sync_iff hj he).mpr ((mask_iff hj he).mp hc)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Residual
