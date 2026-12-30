import InfoGain

/-! One certificate for a full team or any number of detached pairs.
An optimal binary choice recovers every bias from a common mixture
of the conditional marginals. The full-team weight is free. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n k : ℕ} {S : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a s : ℝ} {P Q : Outcome n → ℝ}

lemma edge_sum (hp : Law P) (hq : Law Q) (ha : Supported P (mass p))
    (hb : Supported Q (mass p)) (hs : s∈Set.Icc (0:ℝ) 1) :
    2*norm (gap p P Q s)≤rebate p P Q s := by
  rw [norm,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => edge_kl hp hq ha hb hs e

lemma positive_columns (h : 0<floorPay p t S k a) (ha : a∈Set.Icc (0:ℝ) 1) :
    0<col p t S true ∧ 0<col p t S false := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨pos_of_mul_pos_right h1 (pow_nonneg ha.1 k),
    pos_of_mul_pos_right h2 (pow_nonneg (sub_nonneg.mpr ha.2) k)⟩

theorem all_budget (hn : 2≤n) (hk : n=S.card+2*k) (ht : Admissible t)
    (ha : a∈Set.Ioo (0:ℝ) 1) (hh : 0<floorPay p t S k a) :
    let P := post p t S true
    let Q := post p t S false
    ∃ s∈Set.Icc (0:ℝ) 1,
      2*(k*(s-a)^2+norm (gap p P Q s))≤Real.log (value n)-Real.log (floorPay p t S k a) := by
  obtain ⟨hx,hy⟩ := positive_columns hh (Set.Ioo_subset_Icc_self ha)
  obtain ⟨hp,hp',_,_⟩ := post_data ht hx
  obtain ⟨hq,hq',_,_⟩ := post_data ht hy
  obtain ⟨s,hs,hb⟩ := budget hn hk ht hx hy
  have h1 := Real.log_le_log hh (min_le_left _ _)
  have h2 := Real.log_le_log hh (min_le_right _ _)
  rw [Real.log_mul (pow_pos ha.1 k).ne' hx.ne',Real.log_pow] at h1
  rw [Real.log_mul (pow_pos (sub_pos.mpr ha.2) k).ne' hy.ne',Real.log_pow] at h2
  have h3 : 2*(s-a)^2 ≤ kl (binaryLaw s) (binaryLaw a) := by
    apply pinsker hs (Set.Ioo_subset_Icc_self ha)
    intro b _
    cases b
    · exact sub_pos.mpr ha.2
    exact ha.1
  rw [binary_kl] at h3
  unfold mix at h3 hb
  refine ⟨s,hs,?_⟩
  linarith only [hb,edge_sum hp hq hp' hq' hs,
    mul_le_mul_of_nonneg_left h1 hs.1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)]

def Calibrated (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (a : I) :=
  ∃ s∈Set.Icc (0:ℝ) 1, (0<k → s=(a:ℝ)) ∧
    ∀ e, (p e:ℝ) = mix s (marginal (post p t S true) e true)
      (marginal (post p t S false) e true)

lemma interior_pay {r : I} (hk : 0<k) (hh : 0<floorPay p t S k r) :
    (r:ℝ)∈Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  constructor
  · rcases r.property.1.eq_or_lt with he|he
    · rw [←he,zero_pow hk.ne',zero_mul] at h1
      exact (lt_irrefl _ h1).elim
    exact he
  rcases r.property.2.eq_or_lt with he|he
  · rw [he,sub_self,zero_pow hk.ne',zero_mul] at h2
    exact (lt_irrefl _ h2).elim
  exact he

theorem calibrate (hn : 2≤n) (hk : n=S.card+2*k) (ht : Admissible t) (r : I)
    (hh : value n≤floorPay p t S k r) : Calibrated p t S k r := by
  obtain ⟨a,ha,he,hr⟩ : ∃ a∈Set.Ioo (0:ℝ) 1, floorPay p t S k r=floorPay p t S k a ∧
      (0<k → a=(r:ℝ)) := by
    by_cases h : 0<k
    · exact ⟨r,interior_pay h ((positive n).trans_le hh),rfl,fun _ => rfl⟩
    have h0 : k=0 := by omega
    exact ⟨1/2,by constructor <;> norm_num,by simp [floorPay,h0],fun h' => (h h').elim⟩
  rw [he] at hh
  obtain ⟨s,hs,hu⟩ := all_budget hn hk ht ha ((positive n).trans_le hh)
  let A := gap p (post p t S true) (post p t S false) s
  have hb : 2*((k:ℝ)*(s-a)^2+norm A)≤0 :=
    hu.trans (sub_nonpos.mpr (Real.log_le_log (positive n) hh))
  refine ⟨s,hs,?_,?_⟩
  · intro h
    have ht' : (k:ℝ)*(s-a)^2≤0 := by linarith only [hb,norm_nonneg A]
    have h0 : (s-a)^2≤0 := nonpos_of_mul_nonpos_right ht' (by exact_mod_cast h)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))).trans (hr h)
  intro e
  have ht' : A e^2 ≤ norm A :=
    Finset.single_le_sum (s:=Finset.univ) (f:=fun j => A j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  have h0 : A e^2≤0 := by
    linarith only [ht',hb,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (sq_nonneg (s-a))]
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)) : A e=0)).symm

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
