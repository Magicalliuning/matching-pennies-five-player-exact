import InfoStep

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {P Q : Outcome n → ℝ} {p : Die n → I}
  {S : Finset (Fin n)} {t : Table n} {s r : ℝ}

def gain (k : ℕ) (a b : Die n → ℝ) :=
  2*(norm a-dot a b^2/(k+norm b))

lemma gain_pos (hk : 0<k) {a b : Die n → ℝ} {e : Die n} (he : a e≠0) :
    0<gain k a b := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have ha : 0<norm a := (sq_pos_of_ne_zero he).trans_le
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => a j^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ e))
  have hh := det_lower a b
  unfold det at hh
  unfold gain
  apply mul_pos (by norm_num)
  apply sub_pos.mpr
  rw [div_lt_iff₀ (add_pos_of_pos_of_nonneg hk' (norm_nonneg b))]
  linarith only [hh,mul_pos ha hk']

lemma gain_bound (hk : 0<k) (hp : Law P) (hq : Law Q)
    (ha : Supported P (mass p)) (hb : Supported Q (mass p))
    (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Ioo (0:ℝ) 1) :
    gain k (gap p P Q r) (contrast P Q) ≤
      k*kl (binaryLaw s) (binaryLaw r)+rebate p P Q s := by
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hh : 2*(s-r)^2 ≤ kl (binaryLaw s) (binaryLaw r) := by
    apply pinsker hs (Set.Ioo_subset_Icc_self hr)
    intro b _
    cases b
    · exact sub_pos.mpr hr.2
    exact hr.1
  have hu := floor_kl hp hq ha hb hs hr
  have h : 2*((k:ℝ)*(s-r)^2+norm (gap p P Q s))≤
      k*kl (binaryLaw s) (binaryLaw r)+rebate p P Q s := by
    linarith only [hu,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hk')]
  apply le_trans _ h
  rw [expand p P Q s r,gain]
  have ht : 0<(k:ℝ)+norm (contrast P Q) :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hk') (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sub_le_comm,le_div_iff₀ ht]
  linarith only [sq_nonneg (((k:ℝ)+norm (contrast P Q))*(s-r)+
    dot (gap p P Q r) (contrast P Q))]

def floorPay (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (r : ℝ) :=
  min (r^k*col p t S true) ((1-r)^k*col p t S false)

lemma gain_price (hk : 0<k) (ht : Admissible t) (hx : 0<col p t S true) (hy : 0<col p t S false)
    (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Ioo (0:ℝ) 1) :
    let P := post p t S true
    let Q := post p t S false
    floorPay p t S k r*Real.exp (gain k (gap p P Q r) (contrast P Q)) ≤
      Real.exp (-price P Q k s) := by
  have hh := gain_bound hk (post_data ht hx).1 (post_data ht hy).1
    (post_data ht hx).2.1 (post_data ht hy).2.1 hs hr
  have hu := decompose (post_data ht hx).1 (post_data ht hy).1
    (post_data ht hx).2.1 (post_data ht hy).2.1 s r k
  rw [(post_data ht hx).2.2.2,(post_data ht hy).2.2.2] at hu
  have h0 := pow_pos hr.1 k
  have h1 := pow_pos (sub_pos.mpr hr.2) k
  have hp : 0<floorPay p t S k r := lt_min (mul_pos h0 hx) (mul_pos h1 hy)
  have ha := Real.log_le_log hp (min_le_left _ _)
  have hb := Real.log_le_log hp (min_le_right _ _)
  rw [Real.log_mul h0.ne' hx.ne',Real.log_pow] at ha
  rw [Real.log_mul h1.ne' hy.ne',Real.log_pow] at hb
  dsimp only
  rw [←Real.log_le_iff_le_exp (mul_pos hp (Real.exp_pos _)),
    Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold mix at hu
  linarith only [hu,hh,mul_le_mul_of_nonneg_left ha hs.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)]

theorem improve_table (hk : 0<k) (ht : Admissible t) (hx : 0<col p t S true) (hy : 0<col p t S false) :
    let P := post p t S true
    let Q := post p t S false
    ∃ (q : Die n → I) (s : I), (s:ℝ)∈Set.Ioo (0:ℝ) 1 ∧
      (∀ e, (q e:ℝ)=mix s (marginal P e true) (marginal Q e true)) ∧
      ∀ r∈Set.Ioo (0:ℝ) 1,
        floorPay p t S k r*Real.exp (gain k (gap p P Q r) (contrast P Q)) ≤
          floorPay q t S k s := by
  obtain ⟨q,s,hs,he,hu⟩ := update ht hx hy hk
  exact ⟨q,s,hs,he,fun _ hr => (gain_price hk ht hx hy s.property hr).trans hu⟩

theorem improve_game (hn : n=S.card+2*k) (hk : 0<k) (ht : Admissible t)
    (hx : 0<col p t S true) (hy : 0<col p t S false) :
    let P := post p t S true
    let Q := post p t S false
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ ∀ r∈Set.Ioo (0:ℝ) 1,
      floorPay p t S k r*Real.exp (gain k (gap p P Q r) (contrast P Q)) ≤
        min (probAllHeads f) (probAllTails f) := by
  obtain ⟨q,s,_,_,hu⟩ := improve_table hk ht hx hy
  obtain ⟨f,hf,h1,h2⟩ := SignedPair.realize q t s k hn
  exact ⟨f,hf,by rw [h1,h2];exact hu⟩
end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
