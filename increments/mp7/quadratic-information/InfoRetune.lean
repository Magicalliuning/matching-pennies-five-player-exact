import InfoTest

/-! If the quadratic test fails, changing the biases suffices. The
surviving vertices need not change their response tables. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n : ℕ} {p : Die n → I} {S : Finset (Fin n)} {t : Table n} {c : ℝ}

lemma no_price (hc : 0<c) (ht : Admissible t)
    (hx : 0<col p t S true) (hy : 0<col p t S false) (h : ¬Allows p t S c) :
    ∀ s∈Set.Icc (0:ℝ) 1, price (post p t S true) (post p t S false) 1 s< -Real.log c := by
  intro s hs
  by_contra! hh
  apply h
  apply slack_of_budget hc ht hx hy
  refine ⟨s,hs,?_⟩
  have he := account ht hx hy s
  have hu := odds hx hy s
  unfold price at hh
  rw [Nat.cast_one,one_mul] at hh
  linarith only [he,hu,hh]

theorem retune (hc : c∈Set.Ioo (0:ℝ) 1) (ht : Admissible t)
    (hx : 0<col p t S true) (hy : 0<col p t S false) (h : ¬Allows p t S c) :
    ∃ (q : Die n → I) (r : I), (r:ℝ)∈Set.Ioo (0:ℝ) 1 ∧
      (∀ e, (q e:ℝ)=mix r (marginal (post p t S true) e true)
        (marginal (post p t S false) e true)) ∧
      c<(r:ℝ)*col q t S true ∧ c<(1-(r:ℝ))*col q t S false := by
  obtain ⟨hp,_,ha,_⟩ := post_data ht hx
  obtain ⟨hq,_,hb,_⟩ := post_data ht hy
  obtain ⟨s,hs,h1,h2⟩ := weighted_choice hp hq (neg_pos.mpr (Real.log_neg hc.1 hc.2))
    (no_price hc.1 ht hx hy h)
  have hs' := Set.Ioo_subset_Icc_self hs
  obtain ⟨hu,hv⟩ := tilt_support hp hq hs
  rw [←tilt_mass hp hq hs'] at hu hv h1 h2
  refine ⟨edgeBias hp hq hs',⟨s,hs'⟩,hs,fun _ => rfl,?_,?_⟩
  · simpa only [pow_one] using weighted_lower hp hu t true ha hs.1 h1
  simpa only [pow_one] using weighted_lower hq hv t false hb (sub_pos.mpr hs.2) h2

theorem retune_game (hk : n=S.card+2) (hc : c∈Set.Ioo (0:ℝ) 1)
    (ht : Admissible t) (hx : 0<col p t S true) (hy : 0<col p t S false)
    (h : ¬Allows p t S c) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := by
  obtain ⟨q,r,_,_,h1,h2⟩ := retune hc ht hx hy h
  obtain ⟨f,hf,h3,h4⟩ := SignedPair.realize (S:=S) q t r 1 (by omega)
  exact ⟨f,hf,by rw [h3,h4,pow_one,pow_one];exact lt_min h1 h2⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
