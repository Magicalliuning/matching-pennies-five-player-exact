import PorchPrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {x y c u m n a s : ℝ}

def wage (c n : ℝ) := rate c n * (1-c*n)
def load (a m : ℝ) := Real.sqrt (1+(2*a+a^2)*(1-m))
def spent (a m : ℝ) := Real.sqrt m * load a m

lemma wage_nn (hc : c∈Set.Icc (0:ℝ) (1/2)) (hn : n ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ wage c n := mul_nonneg (rate_nn _ _) (Petal.cp hc hn.2).le

lemma wage_sq (hc : c∈Set.Icc (0:ℝ) (1/2)) (hn : n ∈ Set.Icc (0:ℝ) 1) :
    wage c n ^ 2 = n*(1-c*n)^4/Petal.denum c n := by
  rw [wage,mul_pow,rate_sq hc hn,fac,div_mul_eq_mul_div]
  ring

lemma wage_half (hn : n ∈ Set.Icc (0:ℝ) 1) :
    wage (1/2) n ≤ 514/1000 ∧ wage (1/2) n ≤ Q n := by
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  have h0 := Petal.den_pos hc hn.2
  have h1 : n*(1-1/2*n)^4 ≤ Q n^2*Petal.denum (1/2) n := by
    unfold Q Petal.denum
    linarith only [pow_nonneg (sub_nonneg.mpr hn.2) 3,pow_nonneg (sub_nonneg.mpr hn.2) 5,
      pow_nonneg (sub_nonneg.mpr hn.2) 4]
  have h2 : n*(1-1/2*n)^4 ≤ (514/1000)^2*Petal.denum (1/2) n := by
    rcases hn.2.eq_or_lt with e|e
    · rw [e];norm_num [Petal.denum]
    rw [←sub_nonneg]
    unfold Petal.denum
    rcases lt_or_ge n (2/3) with l|l
    · obtain ⟨v,hv,hv'⟩ := Wedge.rescale hn.1 l
      rw [hv'];field_simp;ring_nf;positivity
    obtain ⟨v,hv,hv'⟩ := Wedge.rescale l e
    rw [hv'];field_simp;ring_nf;positivity
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [wage_sq hc hn,div_le_iff₀ h0]
    exact h2
  apply le_of_sq_le_sq _ (by unfold Q;positivity)
  rw [wage_sq hc hn,div_le_iff₀ h0]
  exact h1

lemma wage_Q (hn : n ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ n) : wage (1/2) n ≤ Q x := by
  apply (wage_half hn).2.trans
  unfold Q
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hn.2) (sub_le_sub_left hx 1) 2]

lemma wage_zero (hn : n ∈ Set.Icc (0:ℝ) (3/5)) : wage 0 n ≤ 655/1000 := by
  have hc : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  have hh : n ∈ Set.Icc (0:ℝ) 1 := ⟨hn.1,by linarith only [hn.2]⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [wage_sq hc hh,div_le_iff₀ (Petal.den_pos hc hh.2)]
  unfold Petal.denum
  linarith only [hn.2]

lemma rate_near (hn : n ∈ Set.Icc (9409/10000:ℝ) 1) :
    rate (1/2) n ≤ (11+89*n)/100 := by
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  have hh : n ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith only [hn.1],hn.2⟩
  apply le_of_sq_le_sq _ (by linarith only [hn.1])
  rw [rate_sq hc hh,fac,div_le_iff₀ (Petal.den_pos hc hn.2),←sub_nonneg]
  unfold Petal.denum
  rcases hn.2.eq_or_lt with e|e
  · rw [e];norm_num
  obtain ⟨v,hv,hv'⟩ := Wedge.rescale hn.1 e
  rw [hv'];field_simp;ring_nf;positivity

lemma spent_nn (a m : ℝ) : 0 ≤ spent a m :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma load_sq (ha : 0≤a) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    load a m ^ 2 = 1+(2*a+a^2)*(1-m) := by
  have hh := sub_nonneg.mpr hm.2
  exact Real.sq_sqrt (by positivity)

lemma spent_sq (ha : 0≤a) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    spent a m ^ 2=m*(1+(2*a+a^2)*(1-m)) := by
  rw [spent,mul_pow,load_sq ha hm,Real.sq_sqrt hm.1]

lemma spent_low (hm : m ∈ Set.Icc (0:ℝ) 1) : spent (2/5) m ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [spent_sq (by norm_num) hm]
  linarith only [sq_nonneg (1-m),hm.2]

lemma spent_mid (hm : m ∈ Set.Icc (0:ℝ) 1) : spent (3/4) m ≤ 1067/1000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [spent_sq (by norm_num) hm]
  linarith only [sq_nonneg (66*m-49)]

lemma spent_high (hm : m ∈ Set.Icc (0:ℝ) 1) (h : Range s x y)
    (ha : 1-pen s x y ≤ m) : spent 2 m ≤ factor s x y := by
  apply le_of_sq_le_sq _ h.factor.le
  rw [spent_sq (by norm_num) hm]
  unfold factor
  linarith only [sq_nonneg (1-m),ha,sq_nonneg (pen s x y)]

lemma load_near (hm : m ∈ Set.Icc (0:ℝ) 1) :
    load (2/5) m ≤ (25+12*(1-m))/25 := by
  apply le_of_sq_le_sq _ (by linarith only [hm.2])
  rw [load_sq (by norm_num) hm]
  linarith only [sq_nonneg (1-m)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
