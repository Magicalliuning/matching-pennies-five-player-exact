import InfoRetune

/-! An outsourced pair forces an interior balance point. The weight
can be chosen without knowing the value of any game. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {P Q : Outcome n → ℝ}

lemma balance_cross {f g : ℝ → ℝ} {A : ℝ}
    (hf : ContinuousOn f (Set.Ioo (0:ℝ) 1)) (hg : ContinuousOn g (Set.Ioo (0:ℝ) 1))
    (hp : ∀ s∈Set.Ioo (0:ℝ) 1, -Real.log s≤f s ∧ -Real.log (1-s)≤g s)
    (h : ∀ s∈Set.Ioo (0:ℝ) 1, mix s (f s) (g s) ≤ A) :
    ∃ s∈Set.Ioo (0:ℝ) 1, f s=g s := by
  obtain ⟨d,hd,h1⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2) (Real.exp_pos (-A)))
  obtain ⟨hd',h2⟩ := lt_min_iff.mp h1
  have hb : d∈Set.Ioo (0:ℝ) 1 := ⟨hd,by linarith⟩
  have hc : 1-d∈Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h3 := (Real.log_lt_iff_lt_exp hd).mpr h2
  have h4 : g d≤f d := by
    by_contra! he
    have ha := h d hb
    unfold mix at ha
    linarith only [ha,h3,(hp d hb).1,mul_le_mul_of_nonneg_left he.le hc.1.le]
  have h5 : f (1-d)≤g (1-d) := by
    by_contra! he
    have ha := h (1-d) hc
    have hr := (hp (1-d) hc).2
    unfold mix at ha
    rw [sub_sub_cancel] at hr
    linarith only [ha,h3,hr,mul_le_mul_of_nonneg_left he.le hc.1.le]
  have hsub : Set.Icc d (1-d) ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ hx => ⟨hd.trans_le hx.1,hx.2.trans_lt hc.2⟩
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (by linarith : d≤1-d)
    ((hg.sub hf).mono hsub) (show (0:ℝ)∈Set.Icc (g d-f d) (g (1-d)-f (1-d)) from
      ⟨sub_nonpos.mpr h4,sub_nonneg.mpr h5⟩)
  exact ⟨s,hsub hs,(sub_eq_zero.mp hs').symm⟩

theorem balance (hp : Law P) (hq : Law Q) (hk : 0<k) :
    ∃ s∈Set.Ioo (0:ℝ) 1,
      kl P (tilt P Q s) - k*Real.log s=price P Q k s ∧
      kl Q (tilt P Q s) - k*Real.log (1-s)=price P Q k s := by
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (price_cont P Q k).continuousOn
  have hf : ContinuousOn (fun s => kl P (tilt P Q s)-k*Real.log s) (Set.Ioo (0:ℝ) 1) :=
    (cost_cont hp (fun s hs => (tilt_support hp hq hs).1)).sub
      (continuousOn_const.mul (continuousOn_id.log (fun _ hs => hs.1.ne')))
  have hg : ContinuousOn (fun s => kl Q (tilt P Q s)-k*Real.log (1-s)) (Set.Ioo (0:ℝ) 1) :=
    (cost_cont hq (fun s hs => (tilt_support hp hq hs).2)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
        (fun _ hs => (sub_pos.mpr hs.2).ne')))
  have hid (s : ℝ) (hs : s∈Set.Ioo (0:ℝ) 1) :
      mix s (kl P (tilt P Q s)-k*Real.log s) (kl Q (tilt P Q s)-k*Real.log (1-s)) =
        price P Q k s := by
    unfold price
    rw [←dual_identity hp hq hs]
    unfold mix bitEntropy
    ring
  have hpos (s : ℝ) (hs : s∈Set.Ioo (0:ℝ) 1) :
      -Real.log s≤kl P (tilt P Q s)-k*Real.log s ∧
      -Real.log (1-s)≤kl Q (tilt P Q s)-k*Real.log (1-s) := by
    have hh : Law (tilt P Q s) := by
      rw [←tilt_mass hp hq (Set.Ioo_subset_Icc_self hs)]
      exact mass_law _
    obtain ⟨h1,h2⟩ := tilt_support hp hq hs
    have h3 := Real.log_nonpos hs.1.le hs.2.le
    have h4 := Real.log_nonpos (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le)
    have h5 : 1≤(k:ℝ) := by exact_mod_cast hk
    constructor
    · linarith only [kl_nonneg hp hh h1,mul_le_mul_of_nonpos_right h5 h3]
    linarith only [kl_nonneg hq hh h2,mul_le_mul_of_nonpos_right h5 h4]
  obtain ⟨s,hs,he⟩ := balance_cross (A:=price P Q k t) hf hg hpos
    (fun s hs => (hid s hs).trans_le (hmax (Set.Ioo_subset_Icc_self hs)))
  have hu := hid s hs
  rw [he] at hu
  unfold mix at hu
  exact ⟨s,hs,by linarith only [hu,he],by linarith only [hu]⟩
end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
