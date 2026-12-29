import InfoLeak
import SignedRealize

/-! An exact price for outsourcing k pairs. All the remaining
private input coordinates stay in the law. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n k : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I}
  {a s u c : ℝ} {S : Finset (Fin n)}

def price (P Q : Outcome n → ℝ) (k : ℕ) (s : ℝ) :=
  potential P Q s + k * bitEntropy s

lemma price_cont (P Q : Outcome n → ℝ) (k : ℕ) : Continuous (price P Q k) :=
  (potential_cont P Q).add (continuous_const.mul
    (Real.continuous_mul_log.neg.sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))

lemma weighted_choice (hp : Law P) (hq : Law Q) (hu : 0<u)
    (h : ∀ s∈Set.Icc (0:ℝ) 1, price P Q k s<u) :
    ∃ s∈Set.Ioo (0:ℝ) 1,
      kl P (tilt P Q s) - k*Real.log s<u ∧
      kl Q (tilt P Q s) - k*Real.log (1-s)<u := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (price_cont P Q k).continuousOn
  have hf : ContinuousOn (fun s => kl P (tilt P Q s)-k*Real.log s) (Set.Ioo (0:ℝ) 1) :=
    (cost_cont hp (fun s hs => (tilt_support hp hq hs).1)).sub
      (continuousOn_const.mul (continuousOn_id.log (fun _ hs => hs.1.ne')))
  have hg : ContinuousOn (fun s => kl Q (tilt P Q s)-k*Real.log (1-s)) (Set.Ioo (0:ℝ) 1) :=
    (cost_cont hq (fun s hs => (tilt_support hp hq hs).2)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
        (fun _ hs => (sub_pos.mpr hs.2).ne')))
  apply select hu hf hg _ (h t ht)
  · intro s hs
    refine le_trans ?_ (hmax (Set.Ioo_subset_Icc_self hs))
    unfold price
    rw [←dual_identity hp hq hs]
    unfold mix bitEntropy
    exact le_of_eq (by ring)
  intro s hs
  have hh : Law (tilt P Q s) := by
    rw [←tilt_mass hp hq (Set.Ioo_subset_Icc_self hs)]
    exact mass_law _
  obtain ⟨h1,h2⟩ := tilt_support hp hq hs
  have h3 := Real.log_nonpos hs.1.le hs.2.le
  have h4 := Real.log_nonpos (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le)
  exact ⟨sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h3).trans
    (kl_nonneg hp hh h1)),sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h4).trans (kl_nonneg hq hh h2))⟩

lemma weighted_lower (hp : Law P) (hm : Supported P (mass p))
    (t : Table n) (b : Bool) (h : ∀ z, 0<P z → SignedPair.unanimous t S b z=1)
    (ha : 0<a) (hu : kl P (mass p)-k*Real.log a< -Real.log c) :
    c<a^k*SignedPair.col p t S b := by
  have h0 (z) : 0≤SignedPair.unanimous t S b z :=
    Finset.prod_nonneg (fun _ _ => (face_range _ _).1)
  obtain ⟨hz,he⟩ := chance_bound hp (mass_law p) hm h0 h
  change 0<SignedPair.col p t S b at hz
  change -Real.log (SignedPair.col p t S b)≤_ at he
  by_contra! hn
  have hl := Real.log_le_log (mul_pos (pow_pos ha k) hz) hn
  rw [Real.log_mul (pow_pos ha k).ne' hz.ne',Real.log_pow] at hl
  linarith only [he,hu,hl]

lemma partial_decode (h : Hits S P Q) :
    (∀ x, 0<P x → SignedPair.unanimous (decoder P) S true x=1) ∧
    (∀ x, 0<Q x → SignedPair.unanimous (decoder P) S false x=1) := by
  classical
  constructor
  · intro x hx
    apply Finset.prod_eq_one
    intro i _
    have hh : ∃ z, 0<P z ∧ ∀ d : SeenDie n i, z d.val≤x d.val := ⟨x,hx,fun _ => le_rfl⟩
    simp only [decoder,if_pos hh,face,↓reduceIte];rfl
  intro y hy
  apply Finset.prod_eq_one
  intro i hi
  have hn : ¬∃ z, 0<P z ∧ ∀ d : SeenDie n i, z d.val≤y d.val := by
    rintro ⟨z,hz,he⟩
    obtain ⟨e,hie,h1,h2⟩ := h z hz y hy i hi
    have h3 : z e≤y e := he ⟨e,hie⟩
    rw [h1,h2] at h3
    exact (by decide : ¬true≤false) h3
  simp only [decoder,if_neg hn,face,Bool.false_eq_true,↓reduceIte]
  norm_num

theorem weighted_realize (hp : Law P) (hq : Law Q) (hs : Hits S P Q)
    (hc : c∈Set.Ioo (0:ℝ) 1) (h : ∀ s∈Set.Icc (0:ℝ) 1, price P Q k s< -Real.log c) :
    ∃ (p : Die n → I) (t : Table n) (r : I), Admissible t ∧
      0<(r:ℝ) ∧ (r:ℝ)<1 ∧
      c<(r:ℝ)^k*SignedPair.col p t S true ∧ c<(1-(r:ℝ))^k*SignedPair.col p t S false := by
  obtain ⟨s,hs',ha,hb⟩ := weighted_choice hp hq (neg_pos.mpr (Real.log_neg hc.1 hc.2)) h
  have he := Set.Ioo_subset_Icc_self hs'
  obtain ⟨h1,h2⟩ := tilt_support hp hq hs'
  rw [←tilt_mass hp hq he] at h1 h2 ha hb
  obtain ⟨hx,hy⟩ := partial_decode hs
  exact ⟨edgeBias hp hq he,decoder P,⟨s,he⟩,decoder_valid _,hs'.1,hs'.2,
    weighted_lower hp h1 (decoder P) true hx hs'.1 ha,
    weighted_lower hq h2 (decoder P) false hy (sub_pos.mpr hs'.2) hb⟩

theorem charge_necessary (hp : Law P) (hq : Law Q) (hs : Hits S P Q)
    (hn : 2≤n) (hk : n=S.card+2*k) :
    ∃ s∈Set.Icc (0:ℝ) 1, -Real.log (value n)≤price P Q k s := by
  by_contra! h
  obtain ⟨p,t,r,_,_,_,h1,h2⟩ := weighted_realize hp hq hs ⟨positive n,below hn⟩ h
  obtain ⟨f,hf,ha,hb⟩ := SignedPair.realize p t r k hk
  have hv : min (probAllHeads f) (probAllTails f)≤value n :=
    le_csSup (payoffs_bounded n) ⟨f,hf,rfl⟩
  rw [ha,hb] at hv
  exact (lt_min h1 h2).not_ge hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
