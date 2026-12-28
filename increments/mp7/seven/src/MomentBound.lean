import Groups
import Local

/-! Turning local moment comparisons into the actual (balanced, two-column)
benchmark. The comparison uses separate effective biases for the two pairs. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def cr (x : ℝ) := x^(1/3:ℝ)
lemma cr_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cr x := Real.rpow_nonneg hx _
lemma cr_cube {x : ℝ} (hx : 0 ≤ x) : (cr x)^3 = x := by
  unfold cr
  convert Real.rpow_inv_natCast_pow (x := x) hx (by decide : 3 ≠ 0) using 2
  norm_num

lemma cube_le {x y : ℝ} (hx : 0 ≤ x) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! hn
  rcases le_or_gt 0 y with h0|h0
  · exact not_lt.mpr h (pow_lt_pow_left₀ hn h0 (by decide))
  · nlinarith only [h,pow_nonneg hx 3,pow_pos (neg_pos.mpr h0) 3]

def triB (x : ℝ) := (1-x)^2*(1+2*x)
lemma triB_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ triB x := by unfold triB; positivity

def PairOK (t : Tab) (p : Bias) (b : Bool) (G : Team) : Prop :=
  cr (mp t p b G) + cr (mp t p (!b) G) ≤ 1

def TrioOK (t : Tab) (p : Bias) (b : Bool) (G : Team) : Prop :=
  ∃ x ∈ Set.Icc (0:ℝ) 1, cr ((mt t p b G)^2) ≤ x^3 ∧ cr ((mt t p (!b) G)^2) ≤ triB x

def FiltersPass (t : Tab) (p : Bias) (s : Split) (b : Bool) :=
  TrioOK t p b s.first ∧ PairOK t p b s.second ∧ PairOK t p b s.third

lemma split_cr (t : Tab) (p : Bias) (b : Bool) (s : Split) :
    winMass t b p ≤ cr ((mt t p b s.first)^2) *
      cr (mp t p b s.second) * cr (mp t p b s.third) := by
  apply cube_le (win_nonneg _ _ _)
  rw [mul_pow,mul_pow,cr_cube (sq_nonneg _),cr_cube (mp_nonneg _ _ _ _),
    cr_cube (mp_nonneg _ _ _ _)]
  exact split_cubic t p b s

lemma separate_pairs {h x a b c d : ℝ} (hx : 0 ≤ x)
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : a+c ≤ 1) (hbd : b+d ≤ 1)
    (hh : h ≤ x * c * d) : h ≤ x * (1 - (a+b)/2)^2 := by
  have hv : (c+d)/2 ≤ 1-(a+b)/2 := by linarith
  have hm : c*d ≤ (1-(a+b)/2)^2 :=
    le_trans (by nlinarith [sq_nonneg (c-d)] : c*d ≤ ((c+d)/2)^2)
      (pow_le_pow_left₀ (by positivity) hv _)
  rw [mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hm hx)

variable {p : Bias} {t : Tab} {s : Split} {b : Bool} {w r : ℝ}

lemma mean_interval {a u c v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (hp : a+c ≤ 1) (hq : u+v ≤ 1) :
    (a+u)/2 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩

lemma first_pairs {a u : ℝ} : a*u ≤ ((a+u)/2)^2 := by
  nlinarith only [sq_nonneg (a-u)]

theorem filters_bound (h : FiltersPass t p s b) (hr : r ∈ Set.Ioo (0:ℝ) 1) (he : rootEq r) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 r (pairBias r) := by
  obtain ⟨⟨x,hx,h1,h2⟩,hp,hq⟩ := h
  let a := cr (mp t p b s.second)
  let c := cr (mp t p (!b) s.second)
  let u := cr (mp t p b s.third)
  let v := cr (mp t p (!b) s.third)
  have ha : 0 ≤ a := cr_nonneg (mp_nonneg _ _ _ _)
  have hc : 0 ≤ c := cr_nonneg (mp_nonneg _ _ _ _)
  have hu : 0 ≤ u := cr_nonneg (mp_nonneg _ _ _ _)
  have hv : 0 ≤ v := cr_nonneg (mp_nonneg _ _ _ _)
  change a+c ≤ 1 at hp
  change u+v ≤ 1 at hq
  have hy := mean_interval ha hu hc hv hp hq
  have hx0 := hx.1
  have hh : winMass t b p ≤ headScore 2 x ((a+u)/2) := by
    refine le_trans (split_cr t p b s) ?_
    change _ * a * u ≤ x^3 * ((a+u)/2)^2
    rw [mul_assoc]
    exact mul_le_mul h1 first_pairs (mul_nonneg ha hu) (pow_nonneg hx0 _)
  have ht : winMass t (!b) p ≤ tailScore 2 x ((a+u)/2) := by
    apply separate_pairs (triB_nonneg hx0) ha hu hc hv hp hq
    refine le_trans (split_cr t p (!b) s) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hc) hv
  have hu' := (min_le_min hh ht).trans
    (balanced_dominates (m:=2) (by decide) hr rfl ((balance hr).mp he) hx hy)
  cases b
  · rw [min_comm]; exact hu'
  · exact hu'

lemma pair_tangent {P Q u : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (h : P/u^2 + Q/(1-u)^2 ≤ 1) : cr P + cr Q ≤ 1 := by
  have ht (z a : ℝ) (hz : 0 ≤ z) (ha : 0 < a) : 3*cr z ≤ 2*a+z/a^2 := by
    have hi := cube_amgm ha.le ha.le (div_nonneg hz (sq_nonneg a))
      (s:=cr z) (by rw [cr_cube hz,← sq,mul_div_cancel₀ _ (by positivity : a^2 ≠ 0)])
    linarith
  linarith only [h, ht P u hP hu.1, ht Q (1-u) hQ (sub_pos.mpr hu.2)]

def MomentTrio (A B x : ℝ) : Prop :=
  2*(1-x)*(A/Real.sqrt (x^3)) + x*(B/Real.sqrt (triB x)) ≤ x*(1-x^2)

lemma cr23_tangent {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    3*cr (u^2) ≤ a + 2*(u/Real.sqrt a) := by
  have hp : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have he : (cr (u^2))^3 = a*(u/Real.sqrt a)*(u/Real.sqrt a) := by
    rw [cr_cube (sq_nonneg u),mul_assoc,← sq,div_pow,Real.sq_sqrt ha.le,
      mul_div_cancel₀ _ ha.ne']
  have hq := div_nonneg hu hp.le
  linarith only [cube_amgm ha.le hq hq he.le]

lemma trio_tangent {A B x : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ha1 : A ≤ 1) (hx : x ∈ Set.Ioo (0:ℝ) 1) (hm : MomentTrio A B x) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, cr (A^2) ≤ z^3 ∧ cr (B^2) ≤ triB z := by
  let z := cr (cr (A^2))
  have hA := cr_nonneg (sq_nonneg A)
  have hz : 0 ≤ z := cr_nonneg hA
  have he : z^3 = cr (A^2) := cr_cube hA
  have hz1 : z ≤ 1 := by
    apply cube_le hz
    rw [he,one_pow]
    apply cube_le hA
    rw [cr_cube (sq_nonneg A),one_pow]
    exact pow_le_one₀ ha ha1
  refine ⟨z,⟨hz,hz1⟩,he.ge,?_⟩
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have ha' := cr23_tangent ha (show 0 < x^3 by positivity)
  have hb' := cr23_tangent hb (show 0 < triB x by unfold triB; positivity)
  have hs : 2*(1-x)*cr (A^2) + x*cr (B^2) ≤ x*(1-x^2) := by
    have hp : 2*(1-x)*x^3 + x*triB x = x*(1-x^2) := by unfold triB; ring
    unfold MomentTrio at hm
    linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2*(1-x) by positivity),
      mul_le_mul_of_nonneg_left hb' hx0.le,hp,hm]
  rw [← he] at hs
  apply le_of_mul_le_mul_left _ hx0
  unfold triB
  linarith only [hs, mul_nonneg (sq_nonneg (x-z)) (show 0 ≤ x+2*z by positivity)]

lemma mt_le (t : Tab) (p : Bias) (b : Bool) (G : Team) : mt t p b G ≤ 1 := by
  apply le_trans _ (avg_one p).le
  unfold mt avg
  apply Finset.sum_le_sum
  intro z _
  have hz := block_range t p b G z
  apply mul_le_mul_of_nonneg_left _ (mass_good _ _)
  unfold moment
  exact mul_le_one₀ hz.2 (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hz.2)

def MomentPair (A B u : ℝ) : Prop := A/u^2+B/(1-u)^2 ≤ 1

theorem tangent_bound (hr : r ∈ Set.Ioo (0:ℝ) 1) (he : rootEq r)
    {x y z : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (ht : MomentTrio (mt t p b s.first) (mt t p (!b) s.first) x)
    (hu : MomentPair (mp t p b s.second) (mp t p (!b) s.second) y)
    (hv : MomentPair (mp t p b s.third) (mp t p (!b) s.third) z) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 r (pairBias r) := by
  apply filters_bound (s:=s) (b:=b) _ hr he
  exact ⟨trio_tangent (mt_nonneg _ _ _ _) (mt_nonneg _ _ _ _) (mt_le _ _ _ _) hx ht,
    pair_tangent (mp_nonneg _ _ _ _) (mp_nonneg _ _ _ _) hy hu,
    pair_tangent (mp_nonneg _ _ _ _) (mp_nonneg _ _ _ _) hz hv⟩

def Survives (p : Bias) (t : Tab) (v w : ℝ) : Prop :=
  PairTest p t v w ∧ Pivots p t ∧ Curvature p t w ∧ PassesLocal p t ∧
    6191442904430897288 / (10:ℝ)^19 < 128*v^2 ∧
    ∀ s b, ¬ FiltersPass t p s b

theorem seven_obstruction_iff {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (he : rootEq r) :
    IsGreatest (groupPairsValues 2) (value 7) ↔
      ∀ (p : Bias) (t : Tab) (v w : ℝ), Survives p t v w →
        v ≤ r^3 * (2*r^2/(1+r))^2 := by
  constructor
  · exact fun hall p t v w hc => (seven_pair_iff hr he).mp hall p t v w hc.1
  · intro hall
    apply (seven_iff hr he).mpr
    obtain ⟨q,u,w,hq⟩ := least_exists
    suffices h : value 7 ≤ headScore 2 r (pairBias r) by
      exact fun f hf => (le_csSup (payoffs_bounded 7) ⟨f,hf,rfl⟩).trans h
    by_cases hc : ∃ s b, FiltersPass u q s b
    · obtain ⟨s,b,hs⟩ := hc
      have h := filters_bound hs hr he
      rwa [hq.balancedH,hq.balancedT,min_self] at h
    push Not at hc
    exact hall q u _ w ⟨hq.pair_test,hq.pivots,hq.curvature,hq.passes,necessary_product,hc⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
