import GateBalance
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b c : Bool} {w : ℝ} {i : Player}
  {X Y K : Kernel} {m n D e : ℝ}

def premium (F G : Kernel) : Kernel := fun z => 1+3*pair F G z
def saving (F G : Kernel) : Kernel := fun z => (1-3/5*F z)*(1-G z)
def high (m n : ℝ) := max ((1+3*m*n)^2) (16*m*n)
def low (m n : ℝ) := max ((1-m)*(1-n)) ((1-3/5*m)^2*(1-n))

lemma nonneg_high (m n : ℝ) : 0 ≤ high m n := le_max_of_le_left (sq_nonneg _)
lemma nonneg_low (m : ℝ) (hn : n≤1) : 0 ≤ low m n :=
  le_max_of_le_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hn))

lemma upper_cost (hm : m ∈ Set.Icc (0:ℝ) 1) (hn : n ∈ Set.Icc (0:ℝ) 1)
    (hD : 0≤D) (he : 0≤e) (h1 : D≤4*e) (h2 : D≤e+3*m*n) (h3 : e≤1) :
    D^2 ≤ e*high m n := by
  let a := Real.sqrt (high m n)
  have hh : a^2=high m n := Real.sq_sqrt (nonneg_high _ _)
  have hv : (4*(m*n))^2 ≤ m*n*a^2 := by
    rw [hh]
    have hx := le_max_right ((1+3*m*n)^2) (16*m*n)
    unfold high
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hm.1 hn.1)]
  rw [←hh]
  rcases le_total e (m*n) with h|h
  · exact chord (r:=4) (s:=0) he h (by simp) (by simpa using hv) hD (by simpa using h1)
  have ht : (1+3*m*n)^2 ≤ 1*a^2 := by rw [hh,one_mul];exact le_max_left _ _
  exact chord (r:=1) (s:=3*m*n) h h3 (by linarith only [hv]) (by simpa using ht) hD (by simpa using h2)

lemma lower_cost (hm : m ∈ Set.Icc (0:ℝ) 1) (hn : n ∈ Set.Icc (0:ℝ) 1)
    (hD : 0≤D) (he : 0≤e) (h1 : D≤e) (h2 : D≤2/5*e+3/5*((1-m)*(1-n)))
    (h3 : D≤(1-3/5*m)*(1-n)) : D^2 ≤ e*low m n := by
  let a := Real.sqrt (low m n)
  have hh : a^2=low m n := Real.sq_sqrt (nonneg_low _ hn.2)
  have hl := sub_nonneg.mpr hn.2
  have hv : ((1-m)*(1-n))^2 ≤ (1-m)*(1-n)*a^2 := by
    rw [hh,sq]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (sub_nonneg.mpr hm.2) hl)
  have ht : ((1-3/5*m)*(1-n))^2 ≤ (1-n)*a^2 := by
    rw [hh]
    have hx := le_max_right ((1-m)*(1-n)) ((1-3/5*m)^2*(1-n))
    unfold low
    linarith only [mul_le_mul_of_nonneg_left hx hl]
  rw [←hh]
  rcases le_total e ((1-m)*(1-n)) with h|h
  · exact chord (r:=1) (s:=0) he h (by simp) (by simpa using hv) hD (by simpa using h1)
  rcases le_total e (1-n) with h'|h'
  · exact chord h h' (by linarith only [hv]) (by linarith only [ht]) hD h2
  exact (pow_le_pow_left₀ hD h3 2).trans (ht.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _)))

lemma mixed_price (hm : m ∈ Set.Icc (0:ℝ) 1) (hn : n ∈ Set.Icc (0:ℝ) 1) :
    (1+3*m*n)^2*((1-3/5*m)^2*(1-n)) ≤ 1 := by
  rcases hn.2.eq_or_lt with en|en
  · rw [en];ring_nf;norm_num
  have hu : 0 ≤ (1+3*m*n)*(1-3/5*m) :=
    mul_nonneg (by have h := hm.1;have g := hn.1;positivity) (by linarith only [hm.2])
  rw [←mul_assoc,←mul_pow]
  rcases le_or_gt n (1/5) with h|h
  · have hh : (1+3*m*n)*(1-3/5*m) ≤ 1 := by
      linarith only [mul_nonneg (sq_nonneg m) hn.1,mul_le_mul_of_nonneg_left h hm.1]
    exact mul_le_one₀ (pow_le_one₀ hu hh) (sub_nonneg.mpr hn.2) (sub_le_self _ hn.1)
  have he : (1+3*m*n)*(1-3/5*m) ≤ (5*n+1)^2/(20*n) := by
    rw [le_div_iff₀ (by linarith only [h])]
    linarith only [sq_nonneg (5*n-1-6*n*m)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu he 2)
    (sub_nonneg.mpr hn.2)) ?_
  rw [div_pow,div_mul_eq_mul_div,div_le_one (by have h0 : 0<n := lt_trans (by norm_num) h;positivity),
    ←sub_nonneg]
  obtain ⟨v,hv,h2⟩ := Wedge.rescale h.le en
  rw [h2]
  field_simp;ring_nf;positivity

lemma low_price (hm : m ∈ Set.Icc (0:ℝ) 1) (hn : n ∈ Set.Icc (0:ℝ) 1) :
    high m n*low m n ≤ 1 := by
  have h0 : 0 ≤ m*n := mul_nonneg hm.1 hn.1
  have h1 : m*n ≤ 1 := mul_le_one₀ hm.2 hn.1 hn.2
  have h2 : m*(1-m) ≤ 1/4 := by linarith only [sq_nonneg (2*m-1)]
  have h3 : n*(1-n) ≤ 1/4 := by linarith only [sq_nonneg (2*n-1)]
  have h4 : m*(1-3/5*m)^2 ≤ 1/4 := by
    linarith only [mul_nonneg (sq_nonneg (9*m-5)) (show 0≤20-9*m by linarith [hm.2])]
  have h5 : (1+3*m*n)^2*((1-m)*(1-n)) ≤ 1 := by
    let s := Real.sqrt (m*n)
    have hs : s^2=m*n := Real.sq_sqrt h0
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs1 : s ≤ 1 := le_of_sq_le_sq (by rw [hs,one_pow];exact h1) zero_le_one
    have hmn : 2*s ≤ m+n := le_of_sq_le_sq (by linarith only [hs,sq_nonneg (m-n)])
      (add_nonneg hm.1 hn.1)
    have hv : (1+3*s^2)*(1-s) ≤ 1 := by
      linarith only [mul_nonneg hs0 (sq_nonneg (2*s-1)),hs0]
    have hx := pow_le_pow_left₀ (mul_nonneg (show 0≤1+3*s^2 by positivity)
      (sub_nonneg.mpr hs1)) hv 2
    rw [mul_pow,hs,one_pow,←mul_assoc 3 m n] at hx
    exact (mul_le_mul_of_nonneg_left (show (1-m)*(1-n)≤(1-s)^2 by linarith only [hmn,hs])
      (sq_nonneg _)).trans hx
  unfold high low
  rcases le_total ((1+3*m*n)^2) (16*m*n) with h|h <;>
    rcases le_total ((1-m)*(1-n)) ((1-3/5*m)^2*(1-n)) with h'|h'
  · rw [max_eq_right h,max_eq_right h']
    linarith only [mul_le_mul h4 h3 (mul_nonneg hn.1 (sub_nonneg.mpr hn.2)) (by norm_num)]
  · rw [max_eq_right h,max_eq_left h']
    linarith only [mul_le_mul h2 h3 (mul_nonneg hn.1 (sub_nonneg.mpr hn.2)) (by norm_num)]
  · rw [max_eq_left h,max_eq_right h']
    exact mixed_price hm hn
  rw [max_eq_left h,max_eq_left h']
  exact h5

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
