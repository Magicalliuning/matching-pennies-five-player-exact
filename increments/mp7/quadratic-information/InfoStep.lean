import InfoBalance

/-! One simultaneous update. The same scalar is used for every
retuned edge and for every detached pair. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I}
  {S : Finset (Fin n)} {t : Table n} {s r : ℝ}

lemma decompose (hp : Law P) (hq : Law Q) (ha : Supported P (mass p))
    (hb : Supported Q (mass p)) (s r : ℝ) (k : ℕ) :
    mix s (kl P (mass p)-k*Real.log r) (kl Q (mass p)-k*Real.log (1-r)) =
      price P Q k s + k*kl (binaryLaw s) (binaryLaw r) + rebate p P Q s := by
  have h := Information.split hp hq ha hb s
  rw [binary_kl]
  unfold rebate price mix
  unfold mix at h
  linarith only [h]

lemma lower_face (hp : Law P) (hu : Supported P (mass p)) (t : Table n) (b : Bool)
    (h : ∀ z, 0<P z → unanimous t S b z=1) (hs : 0<s) (k : ℕ) :
    Real.exp (-(kl P (mass p) - k*Real.log s)) ≤ s^k*col p t S b := by
  obtain ⟨hz,he⟩ := chance_bound hp (mass_law p) hu
    (show ∀ z, 0≤unanimous t S b z from
      fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) h
  change 0<col p t S b at hz
  change -Real.log (col p t S b)≤_ at he
  rw [←Real.le_log_iff_exp_le (mul_pos (pow_pos hs k) hz),
    Real.log_mul (pow_pos hs k).ne' hz.ne',Real.log_pow]
  linarith only [he]

theorem choose_update (hp : Law P) (hq : Law Q) (hk : 0<k) :
    ∃ (q : Die n → I) (s : I), (s:ℝ)∈Set.Ioo (0:ℝ) 1 ∧
      (∀ e, (q e:ℝ)=mix s (marginal P e true) (marginal Q e true)) ∧
      Supported P (mass q) ∧ Supported Q (mass q) ∧
      kl P (mass q)-k*Real.log s=price P Q k s ∧
      kl Q (mass q)-k*Real.log (1-(s:ℝ))=price P Q k s := by
  obtain ⟨u,hu,h1,h2⟩ := balance hp hq hk
  have hu' := Set.Ioo_subset_Icc_self hu
  obtain ⟨h3,h4⟩ := tilt_support hp hq hu
  rw [←tilt_mass hp hq hu'] at h1 h2 h3 h4
  exact ⟨edgeBias hp hq hu',⟨u,hu'⟩,hu,fun _ => rfl,h3,h4,h1,h2⟩

theorem unique_peak (hp : Law P) (hq : Law Q) (hk : 0<k) :
    ∃ s∈Set.Ioo (0:ℝ) 1, ∀ r∈Set.Icc (0:ℝ) 1,
      price P Q k r+2*k*(r-s)^2 ≤ price P Q k s := by
  obtain ⟨q,s,hs,_,ha,hb,h1,h2⟩ := choose_update hp hq hk
  refine ⟨s,hs,fun r hr => ?_⟩
  have h := decompose hp hq ha hb r s k
  rw [h1,h2] at h
  have hu := floor_kl hp hq ha hb hr hs
  have h0 : 1≤(k:ℝ) := by exact_mod_cast hk
  have hh : 2*(r-(s:ℝ))^2 ≤ kl (binaryLaw r) (binaryLaw s) := by
    apply pinsker hr s.property
    intro b _
    cases b
    · exact sub_pos.mpr hs.2
    exact hs.1
  unfold mix at h
  linarith only [h,hu,norm_nonneg (gap q P Q r),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h0)]

theorem update (ht : Admissible t) (hx : 0<col p t S true) (hy : 0<col p t S false)
    (hk : 0<k) :
    let P := post p t S true
    let Q := post p t S false
    ∃ (q : Die n → I) (s : I), (s:ℝ)∈Set.Ioo (0:ℝ) 1 ∧
      (∀ e, (q e:ℝ)=mix s (marginal P e true) (marginal Q e true)) ∧
      Real.exp (-price P Q k s) ≤
        min ((s:ℝ)^k*col q t S true) ((1-(s:ℝ))^k*col q t S false) := by
  obtain ⟨hp,_,ha,_⟩ := post_data ht hx
  obtain ⟨hq,_,hb,_⟩ := post_data ht hy
  obtain ⟨q,s,hs,he,hu,hv,h1,h2⟩ := choose_update hp hq hk
  have h3 := lower_face hp hu t true ha hs.1 k
  have h4 := lower_face hq hv t false hb (sub_pos.mpr hs.2) k
  rw [h1] at h3
  rw [h2] at h4
  exact ⟨q,s,hs,he,le_min h3 h4⟩
end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
