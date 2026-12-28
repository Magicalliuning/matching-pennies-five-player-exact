import HarmonicFees
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section

variable {x y s h k τ j P A B l m n : ℝ}

def weight (x y τ : ℝ) := (x+y-2*x*y)*τ

lemma weight_pos (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : 0<τ) : 0<weight x y τ := by
  apply mul_pos _ hz
  linarith only [mul_pos hx.1 (sub_pos.mpr hy.2),mul_pos hy.1 (sub_pos.mpr hx.2)]

/-- The harmonic-mean tangent cancels the symmetric first-order terms. -/
lemma line (hx : 0<x) (hy : 0<y) (hm : x*y*τ*m ∈ Set.Icc (0:ℝ) 1)
    (hl : l ∈ Set.Icc (0:ℝ) 1)
    (hp : value 7 ≤ x*y*τ*m*l^2) (hn : value 7 ≤ B*n*(1-l)^2)
    (hj : j ∈ Set.Ioo (0:ℝ) 1) (he : rootEq j)
    (hv : headScore 2 j (pairBias j)<value 7) :
    1-x*y < weight x y τ*m+B*n := by
  by_contra! ha
  let u := 2*x*y/(x+y)
  have hd := add_pos hx hy
  have hu : 0<u := div_pos (by positivity) hd
  have hu' : u*(x+y)=2*x*y := div_mul_cancel₀ _ hd.ne'
  have hs : u^2 ≤ x*y := by
    apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    rw [←mul_pow,hu']
    linarith only [mul_nonneg (mul_pos hx hy).le (sq_nonneg (x-y))]
  apply hv.not_ge
  apply Porch.tangent_exact hu hm hl hp _ hj he
  refine (mul_le_mul_of_nonneg_left hn hu.le).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold weight at ha
  linarith only [mul_le_mul_of_nonneg_left ha hu.le,mul_le_mul_of_nonneg_left hs hu.le,
    congrArg (fun a => a*τ*m) hu']

lemma identity (hD : OneHigh.massD x y s h k*τ = TwoHigh.meanNum x y s) :
    weight x y τ*((h+k)/2)+J x y s =
      1-x*y + x*y*(1-s)*(1-τ) + (y-x)*τ*(h-k)/2 := by
  unfold OneHigh.massD TwoHigh.meanNum theta at hD
  unfold weight J dark span off
  linarith only [hD]

/-- A region containing a neighbourhood of a symmetric optimal triangle.
No equality of either the biases or the two exterior response functions is used. -/
structure Zone (x y s h k τ q : ℝ) : Prop where
  high : 19/20≤h
  high' : 19/20≤k
  low : q≤1/20
  dual : J x y s/weight x y τ ∈ Set.Icc (43/50:ℝ) (13/10)
  small : OneHigh.massD x y s h k ≤ 4*x*(1-y)
  error : OneHigh.massD x y s h k*(1-τ) ≤ 3/4*weight x y τ
  spread : (y-x)*τ ≤ weight x y τ/10

lemma close {q : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : τ ∈ Set.Ioo (0:ℝ) 1) (ho : x≤y) (hmax : h≤1) (hk : k≤1) (hq : 0≤q)
    (hh : OneHigh.massD x y s h k*τ = TwoHigh.meanNum x y s)
    (hR : x*y*(1-s) ≤ OneHigh.massD x y s h k*q^2)
    (H : Zone x y s h k τ q)
    (h1 : 1-x*y < weight x y τ*((h+k)/2-9/100*q)+J x y s)
    (h2 : k≤h → 1-x*y < weight x y τ*((h+k)/2-3*(1-k)/25)+J x y s) : False := by
  let A := weight x y τ
  have ha : 0<A := weight_pos hx hy hz.1
  have h3 : x*y*(1-s)*(1-τ) ≤ 3/80*A*q := by
    have h4 := mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hz.2.le)
    have h5 := mul_le_mul_of_nonneg_right H.error (sq_nonneg q)
    unfold A at *
    linarith only [h4,h5,mul_le_mul_of_nonneg_left H.low (mul_nonneg ha.le hq)]
  have h4 := identity hh
  unfold A at *
  rcases le_total h k with h0|h0
  · linarith only [h1,h3,h4,mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr ho) hz.1.le) (sub_nonpos.mpr h0),mul_nonneg ha.le hq]
  have h5 := mul_le_mul_of_nonneg_right H.spread (sub_nonneg.mpr hk)
  have h6 := mul_le_mul_of_nonneg_left (show h-k≤1-k by
    linarith only [hmax]) (mul_nonneg (sub_nonneg.mpr ho) hz.1.le)
  linarith only [h5,h6,h1,h2 h0,h3,h4,mul_nonneg ha.le hq,mul_nonneg ha.le (sub_nonneg.mpr hk)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Harmonic
