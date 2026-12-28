import SoloNorm
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {k L u v t X Y U V a b m n s h x y : ℝ}

def rim (t u : ℝ) := t+u-t*u
def rat (k L u : ℝ) := k*L/(8*u)
def mark (k L u : ℝ) := 8*u+k*L
def crest (a : ℝ) := 4*(1+a)^3/(27*a)
def stiff (k L u : ℝ) := (L-u^2)*(8+k*u)^2/(64*L)
def soft (k L u : ℝ) := mark k L u^3/(432*k*L*u^2)
def endval (k L : ℝ) := 1+(16*k+k^2)*L/64
def finalJ (L t u : ℝ) := L^2-(1-L)*t*u

lemma crest_bound (ha : 0 < a) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    power a m ≤ crest a := by
  unfold power crest
  rw [le_div_iff₀ (by positivity)]
  have hh : 0 ≤ 4*(1+a)-3*a*m := by
    linarith only [ha,mul_le_of_le_one_right ha.le hm.2]
  linarith only [mul_nonneg (sq_nonneg (1+a-3*a*m)) hh]

lemma crest_soft (hk : 0 < k) (hl : 0 < L) (hu : 0 < u) :
    crest (rat k L u)=soft k L u := by
  unfold crest rat soft mark
  field_simp
  ring

lemma past_peak (ha : 0 < a) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (h : v ≤ m) (hv : 1+a ≤ 3*a*v) : power a m ≤ power a v := by
  have hp : 0 ≤ 1+a*(1-m) := by linarith only [mul_le_of_le_one_right ha.le hm.2]
  have h0 : 0 ≤ a*v := by linarith only [ha,hv]
  have he : 0 ≤ a*v*((1+a*(1-v))+(1+a*(1-m)))-(1+a*(1-m))^2 := by
    linarith only [mul_nonneg h0 (mul_nonneg ha.le (sub_nonneg.mpr h)),
      mul_nonneg (sub_nonneg.mpr hv) hp,mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h)) hp]
  unfold power
  linarith only [mul_nonneg (sub_nonneg.mpr h) he]

lemma peak_test (hk : 0 < k) (hl : 0 < L) (hu : 0 < u)
    (hs : 2*u-u^2 ≤ L) (hb : 5*k*u ≤ 4*k-8) :
    1+rat k L u ≤ 3*rat k L u*(1-u^2/L) := by
  unfold rat
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hk.le,mul_le_mul_of_nonneg_right hb hu.le]

lemma stiff_eq (k : ℝ) (hl : 0 < L) (hu : 0 < u) :
    power (rat k L u) (1-u^2/L)=stiff k L u := by
  unfold power rat stiff
  field_simp
  ring

lemma convex_sq {p q r s : ℝ} (hu : 0 ≤ u) (hU : u ≤ U) (h0 : q^2 ≤ s)
    (h1 : (p*U+q)^2 ≤ r*U+s) : (p*u+q)^2 ≤ r*u+s := by
  rcases (hu.trans hU).eq_or_lt with h|h
  · have hu' : u=0 := by linarith
    rw [hu'];simpa using h0
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left h1 hu,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hU),
    mul_nonneg (mul_nonneg (mul_nonneg hu h.le) (sub_nonneg.mpr hU)) (sq_nonneg p)]

lemma corner_reduce (hu : 0 ≤ u) (hU : u ≤ U) (hv : 0 ≤ v) (hV : v ≤ V)
    (ha : a^2*U ≤ 1) (hb : b^2*V ≤ 1)
    (hc : (budget a b U V-1)^2 ≤ U+V-U*V) :
    (budget a b u v-1)^2 ≤ u+v-u*v := by
  have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (sq_nonneg b) |>.trans hb) hv
  have h1 := mul_le_mul_of_nonneg_left ha (hu.trans hU)
  have h2 : ((b+a*b*U)*v+a*U)^2 ≤ (1-U)*v+U := by
    apply convex_sq hv hV
    · linarith only [h1]
    unfold budget at hc
    linarith only [hc]
  have h3 : ((a+a*b*v)*u+b*v)^2 ≤ (1-v)*u+v := by
    apply convex_sq hu hU
    · linarith only [h0]
    linarith only [h2]
  unfold budget
  linarith only [h3]

lemma rat_order (hk : 0 < k) (hL : 0 < L) (hu : 0 < u) (hut : u ≤ t) :
    rat k L t ≤ rat k L u :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma rat_side (hk : k ∈ Set.Ioc (0:ℝ) 8) (hl : L ∈ Set.Ioc (0:ℝ) 1) (hu : 0 < u) :
    (rat k L u)^2*(u^2/L) ≤ 1 := by
  have h0 := hl.1
  have h1 : (rat k L u)^2*(u^2/L)=k^2*L/64 := by
    unfold rat
    field_simp
    ring
  rw [h1]
  linarith only [mul_le_of_le_one_right (sq_nonneg k) hl.2,pow_le_pow_left₀ hk.1.le hk.2 2]

lemma rat_corner (hl : 0 < L) (_hu : 0 < u) (_ht : 0 < t)
    (hc : L^2*(8*k*(t+u)+k^2*t*u)^2 ≤ 4096*(L^2-(1-L)*(t+u)^2))
    (he : L=rim t u) :
    (budget (rat k L u) (rat k L t) (u^2/L) (t^2/L)-1)^2 ≤ u^2/L+t^2/L-u^2/L*(t^2/L) := by
  have h1 : budget (rat k L u) (rat k L t) (u^2/L) (t^2/L)-1 =
      (8*k*(t+u)+k^2*t*u)/64 := by
    unfold budget rat
    field_simp
    ring
  have h2 : u^2/L+t^2/L-u^2/L*(t^2/L)=(L^2-(1-L)*(t+u)^2)/L^2 := by
    field_simp
    rw [he];unfold rim;ring
  rw [h1,h2,le_div_iff₀ (pow_pos hl _)]
  linarith only [hc]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
