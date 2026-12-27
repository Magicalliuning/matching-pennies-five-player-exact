import CrossCover

/-! An all-natural-number form of the original assertion, with no strategy variables. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction

variable {n : ℕ}

def nWeight (u d : Die n → ℕ) (A : Finset (Outcome n)) : ℕ :=
  ∑ z ∈ A, ∏ e, if z e then u e else d e - u e

def capNum (m r s : ℕ) :=
  max (r^3 * (2*r^2)^m)
    ((s-r)^2 * (s+2*r) * (s*(s+r)-2*r^2)^m)

def capDen (m r s : ℕ) := s^3 * (s*(s+r))^m

def IntegerBound (n : ℕ) : Prop :=
  ∀ (u d : Die n → ℕ) (A B : Finset (Outcome n)), CrossCover A B →
    (∀ e, 0 < d e ∧ u e ≤ d e) →
    ∀ r s : ℕ, 0 < s → r ≤ s →
      min (nWeight u d A) (nWeight u d B) * capDen ((n-3)/2) r s ≤
      capNum ((n-3)/2) r s * ∏ e, d e

lemma fraction_lift (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ r s : ℕ, 0 < s ∧ r ≤ s ∧ q = (r : ℚ) / s := by
  have h : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have he : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    have h' : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg h]
    rw [h',Rat.num_div_den]
  refine ⟨q.num.natAbs,q.den,q.den_pos,?_,he⟩
  rw [he,div_le_one (by exact_mod_cast q.den_pos : 0 < (q.den:ℚ))] at h1
  exact_mod_cast h1

lemma fraction_range {r s : ℕ} (hs : 0 < s) (hr : r ≤ s) :
    0 ≤ (r:ℚ) / s ∧ (r:ℚ)/s ≤ 1 := by
  exact ⟨by positivity,(div_le_one (by positivity : 0 < (s:ℚ))).mpr (by exact_mod_cast hr)⟩

lemma weight_lift (u d : Die n → ℕ) (A : Finset (Outcome n))
    (h : ∀ e, 0 < d e ∧ u e ≤ d e) :
    qWeight (fun e => (u e:ℚ)/d e) A =
      (nWeight u d A : ℚ) / ((∏ e, d e : ℕ) : ℚ) := by
  unfold qWeight qMass nWeight
  rw [Nat.cast_sum,Nat.cast_prod,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Nat.cast_prod,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases he : z e
  · simp only [Bool.false_eq_true, ↓reduceIte,Nat.cast_sub (h e).2]
    have hn : (d e:ℚ) ≠ 0 := by exact_mod_cast (h e).1.ne'
    rw [sub_div,div_self hn]
  · simp

lemma max_div_pos (a b : ℚ) {c : ℚ} (hc : 0 < c) :
    max a b / c = max (a/c) (b/c) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h hc.le)]

lemma min_div_pos (a b : ℚ) {c : ℚ} (hc : 0 < c) :
    min (a/c) (b/c) = min a b / c := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hc.le)]

lemma cap_lift (m r s : ℕ) (hs : 0 < s) (hr : r ≤ s) :
    qCap m ((r:ℚ)/s) = (capNum m r s : ℚ) / (capDen m r s : ℚ) := by
  have h1 : 2*r^2 ≤ s*(s+r) := by nlinarith
  have hp : 0 < (s:ℚ) := by positivity
  have hq : 0 < (s:ℚ)+r := by positivity
  have hb : qBias ((r:ℚ)/s) = 2*(r:ℚ)^2 / (s*(s+(r:ℚ))) := by
    unfold qBias
    field_simp
  have e : 1 - 2*(r:ℚ)^2 / (s*(s+(r:ℚ))) = (s*(s+(r:ℚ))-2*(r:ℚ)^2) / (s*(s+(r:ℚ))) := by
    rw [sub_div,div_self (by positivity)]
  unfold qCap capNum capDen
  rw [hb,e,Nat.cast_max]
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_sub hr,Nat.cast_sub h1,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [max_div_pos _ _ (by positivity)]
  congr 1
  · rw [div_pow,div_pow,div_mul_div_comm]
  · rw [div_pow]
    field_simp

lemma compare_lift (u d : Die n → ℕ) (A B : Finset (Outcome n))
    (h : ∀ e, 0 < d e ∧ u e ≤ d e)
    (m r s : ℕ) (hs : 0 < s) (hr : r ≤ s) :
    min (qWeight (fun e => (u e:ℚ)/d e) A) (qWeight (fun e => (u e:ℚ)/d e) B) ≤
        qCap m ((r:ℚ)/s) ↔
    min (nWeight u d A) (nWeight u d B) * capDen m r s ≤
      capNum m r s * ∏ e, d e := by
  have h1 : 0 < (∏ e, d e : ℕ) := Finset.prod_pos (fun e _ => (h e).1)
  have h2 : 0 < capDen m r s := by unfold capDen; positivity
  have h1' : 0 < ((∏ e, d e : ℕ) : ℚ) := by positivity
  have h2' : 0 < (capDen m r s : ℚ) := by positivity
  rw [weight_lift u d A h,weight_lift u d B h,cap_lift m r s hs hr,
    min_div_pos _ _ h1',div_le_div_iff₀ h1' h2']
  norm_cast

theorem integerBound_iff (hn : Odd n) (h5 : 5 ≤ n) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔ IntegerBound n := by
  rw [coverBound_iff hn h5]
  constructor
  · intro h u d A B hc hd r s hs hr
    exact (compare_lift u d A B hd _ r s hs hr).mp
      (h _ A B hc (fun e => fraction_range (hd e).1 (hd e).2) _
        (fraction_range hs hr).1 (fraction_range hs hr).2)
  · intro h p A B hc hp x h0 h1
    choose u d hpos hu he using fun e => fraction_lift (p e) (hp e).1 (hp e).2
    obtain ⟨r,s,hs,hr,hx⟩ := fraction_lift x h0 h1
    have hd : ∀ e, 0 < d e ∧ u e ≤ d e := fun e => ⟨hpos e,hu e⟩
    rw [funext he,hx]
    exact (compare_lift u d A B hd _ r s hs hr).mpr (h u d A B hc hd r s hs hr)

#print axioms integerBound_iff

end OMA.S_matching_pennies_pairwise_shared_dice.BinaryReduction
