import InfoRebate

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {S : Finset (Fin n)} {c a s x y : ℝ}

lemma cost_shift (hs : s∈Set.Icc (0:ℝ) 1) (ha : a∈Set.Ioo (0:ℝ) 1) (k : ℕ)
    (hx : 0<x) (hy : 0<y) (hc : 0<c)
    (h1 : c<a^k*x) (h2 : c<(1-a)^k*y) :
    -mix s (Real.log x) (Real.log y)+k*bitEntropy s < -Real.log c := by
  have hw := bin_nonneg hs ha
  rw [binary_kl] at hw
  have h0 := sub_pos.mpr ha.2
  have h3 := Real.log_lt_log hc h1
  have h4 := Real.log_lt_log hc h2
  rw [Real.log_mul (pow_pos ha.1 _).ne' hx.ne',Real.log_pow] at h3
  rw [Real.log_mul (pow_pos h0 _).ne' hy.ne',Real.log_pow] at h4
  let z := min (k*Real.log a+Real.log x) (k*Real.log (1-a)+Real.log y)
  have hz : Real.log c<z := lt_min h3 h4
  have hu : z≤k*Real.log a+Real.log x := min_le_left _ _
  have hv : z≤k*Real.log (1-a)+Real.log y := min_le_right _ _
  unfold mix at hw ⊢
  linarith only [hz,mul_le_mul_of_nonneg_left hu hs.1,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs.2),
    mul_nonneg (Nat.cast_nonneg k) hw]

def Below (S : Finset (Fin n)) (k : ℕ) (c : ℝ) :=
  ∃ P Q : Outcome n → ℝ, Law P ∧ Law Q ∧ Hits S P Q ∧
    ∀ s∈Set.Icc (0:ℝ) 1, price P Q k s< -Real.log c

theorem weighted_iff (hc : c∈Set.Ioo (0:ℝ) 1) :
    Below S k c ↔ ∃ (p : Die n → I) (t : Table n) (r : I), Admissible t ∧
      0<(r:ℝ) ∧ (r:ℝ)<1 ∧
      c<(r:ℝ)^k*col p t S true ∧ c<(1-(r:ℝ))^k*col p t S false := by
  constructor
  · rintro ⟨P,Q,hp,hq,hs,h⟩
    exact weighted_realize hp hq hs hc h
  rintro ⟨p,t,r,ht,h0,h1,hx,hy⟩
  have h2 : 0<col p t S true :=
    pos_of_mul_pos_right (hc.1.trans hx) (pow_nonneg h0.le k)
  have h3 : 0<col p t S false :=
    pos_of_mul_pos_right (hc.1.trans hy) (pow_nonneg (sub_nonneg.mpr h1.le) k)
  obtain ⟨hp,ha,_,hu⟩ := post_data ht h2
  obtain ⟨hq,hb,_,hv⟩ := post_data ht h3
  refine ⟨_,_,hp,hq,post_hits ht h2 h3,?_⟩
  intro s hs
  have hh := weak hp hq ha hb hs
  rw [hu,hv] at hh
  have hl := cost_shift hs ⟨h0,h1⟩ k h2 h3 hc.1 hx hy
  unfold price
  unfold mix at hh hl
  linarith only [hh,hl]

theorem return_profile (hc : c∈Set.Ioo (0:ℝ) 1) (hk : n=S.card+2*k)
    (h : Below S k c) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := by
  obtain ⟨p,t,r,_,_,_,hx,hy⟩ := (weighted_iff hc).mp h
  obtain ⟨f,hf,h1,h2⟩ := SignedPair.realize p t r k hk
  exact ⟨f,hf,by rw [h1,h2];exact lt_min hx hy⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
