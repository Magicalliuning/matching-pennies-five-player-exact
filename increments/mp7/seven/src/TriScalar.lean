import PairMoment

/-! Scalar estimates around a triangle. No numerical oracle is used. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Band (x : ℝ) := x ∈ Set.Icc (16/25 : ℝ) (13/20)
def LTri (x : ℝ) := 2 / (x*(1+x)*Real.sqrt (x^3))
def RTri (x : ℝ) := 1 / ((1-x^2)*Real.sqrt (triB x))
def energy (x H T : ℝ) := LTri x*(H*Real.sqrt H) + RTri x*(T*Real.sqrt T)
def tailTri (a b c : ℝ) := 1-a*b-a*c-b*c+2*a*b*c
def onlyTwo (a b c : ℝ) := 1-a*(b+c-b*c)

variable {x a b c H T : ℝ}

lemma Band.open01 (h : Band x) : x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [h.1],by linarith [h.2]⟩

lemma Band.tri (h : Band x) : triB x ∈ Set.Icc (28175/100000:ℝ) (295488/1000000) := by
  have hl := h.1
  have hu := h.2
  have h0 := h.open01.1
  have h1 := h.open01.2
  unfold triB
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ (39/20 - 2*(13/20:ℝ)^2) + x*(3-2*(13/20:ℝ)-2*x) by
        have hh : 0 ≤ 3-2*(13/20:ℝ)-2*x := by linarith
        positivity)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ (3*(16/25:ℝ) - 2*(16/25:ℝ)^2) + x*(3-2*(16/25:ℝ)-2*x) by
        have hh : 0 ≤ 3-2*(16/25:ℝ)-2*x := by linarith
        positivity)]

lemma Band.geom (ha : Band a) (hb : Band b) (hc : Band c) : Band (cr (a*b*c)) := by
  have h0 := ha.open01.1
  have h1 := hb.open01.1
  have h2 := hc.open01.1
  have he := cr_cube (show 0 ≤ a*b*c by positivity)
  constructor
  · apply cube_le (by norm_num)
    rw [he,show (16/25:ℝ)^3 = 16/25 * (16/25) * (16/25) by ring]
    exact mul_le_mul (mul_le_mul ha.1 hb.1 (by norm_num) h0.le) hc.1
      (by norm_num) (by positivity)
  · apply cube_le (cr_nonneg (by positivity))
    rw [he,show (13/20:ℝ)^3 = 13/20 * (13/20) * (13/20) by ring]
    exact mul_le_mul (mul_le_mul ha.2 hb.2 h1.le (by norm_num)) hc.2 h2.le (by norm_num)

lemma Band.symm_bound (ha : Band a) (hb : Band b) (hc : Band c) :
    tailTri a b c ≤ triB (cr (a*b*c)) := by
  have h0 := ha.open01.1
  have h1 := hb.open01.1
  have h2 := hc.open01.1
  have he := cr_cube (show 0 ≤ a*b*c by positivity)
  have hu : (cr (a*b*c)^2)^3 = (a*b)*(a*c)*(b*c) := by
    rw [← pow_mul, mul_comm (2:ℕ) 3,pow_mul,he]
    ring
  have hg := cube_amgm (by positivity) (by positivity) (by positivity) hu.le
  unfold tailTri triB
  linarith only [hg,he]

lemma Band.coeffs (h : Band x) :
    LTri x ∈ Set.Icc (0:ℝ) (373/100) ∧ RTri x ∈ Set.Icc (0:ℝ) (327/100) := by
  have h0 := h.open01.1
  have h1 : 0 < 1-x^2 := by nlinarith [h.open01.2]
  have hb0 : 0 < triB x := by linarith [h.tri.1]
  have ha : 512/1000 ≤ Real.sqrt (x^3) := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by norm_num : (512/1000:ℝ)^2 ≤ (16/25)^3)
      (pow_le_pow_left₀ (by norm_num) h.1 _)
  have hb : 53/100 ≤ Real.sqrt (triB x) := by
    apply Real.le_sqrt_of_sq_le
    linarith [h.tri.1]
  unfold LTri RTri
  refine ⟨⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩,
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩⟩
  · have hl : 16/25 * (1+16/25) * (512/1000) ≤ x*(1+x)*Real.sqrt (x^3) :=
      mul_le_mul (mul_le_mul h.1 (add_le_add_right h.1 _) (by norm_num) h0.le)
        ha (by norm_num) (by positivity)
    linarith
  · have hr : 1-(13/20:ℝ)^2 ≤ 1-x^2 := sub_le_sub_left (pow_le_pow_left₀ h0.le h.2 _) _
    have hl := mul_le_mul hr hb (by norm_num) h1.le
    linarith

lemma Band.exact (h : Band x) : energy x (x^3) (triB x) = 1 := by
  have h0 := h.open01.1
  have h1 := h.open01.2
  have h2 : 0 < 1-x^2 := by nlinarith
  have hb : 0 < triB x := by linarith [h.tri.1]
  unfold energy LTri RTri
  field_simp
  unfold triB
  ring

lemma Band.link (h : Band x) (H T : ℝ) :
    LTri x*H + RTri x*T ≤ 1 ↔ MomentTrio H T x := by
  have h0 := h.open01.1
  have h1 := h.open01.2
  have h2 : 0 < 1-x^2 := by nlinarith
  have hb : 0 < triB x := by linarith [h.tri.1]
  have he : x*(1-x^2)*(LTri x*H + RTri x*T) =
      2*(1-x)*(H/Real.sqrt (x^3))+x*(T/Real.sqrt (triB x)) := by
    unfold LTri RTri
    field_simp
    ring
  unfold MomentTrio
  rw [← he]
  exact (mul_le_iff_le_one_right (mul_pos h0 h2)).symm

lemma energy_le (hx : Band x) (hh : 0 ≤ H) (ht : 0 ≤ T)
    {a b : ℝ} (ha : H ≤ a^2) (hb : T ≤ b^2) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    energy x H T ≤ 373/100 * (H*a) + 327/100 * (T*b) := by
  have hm := hx.coeffs
  have h1 := (Real.sqrt_le_iff.mpr ⟨ha0,ha⟩)
  have h2 := (Real.sqrt_le_iff.mpr ⟨hb0,hb⟩)
  exact add_le_add (mul_le_mul hm.1.2 (mul_le_mul_of_nonneg_left h1 hh) (by positivity)
    (by norm_num)) (mul_le_mul hm.2.2 (mul_le_mul_of_nonneg_left h2 ht) (by positivity)
    (by norm_num))

lemma energy_clean (hx : Band x) (hh : 0 ≤ H) (ht : 0 ≤ T) (hH : H ≤ x^3)
    (hT : T ≤ triB x) : energy x H T ≤ 1 := by
  have hm := hx.coeffs
  refine le_trans (b := energy x (x^3) (triB x)) ?_ hx.exact.le
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hH (Real.sqrt_le_sqrt hH)
    (Real.sqrt_nonneg _) (hh.trans hH)) hm.1.1) (mul_le_mul_of_nonneg_left
      (mul_le_mul hT (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _) (ht.trans hT)) hm.2.1)

lemma Band.two (ha : Band a) (hb : Band b) (hc : Band c) :
    onlyTwo a b c ≤ 442944/1000000 := by
  have hl : b+c-b*c ≥ 16/25+16/25-(16/25:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hc.open01.2.le),hc.1]
  unfold onlyTwo
  linarith only [mul_le_mul ha.1 hl (by norm_num) ha.open01.1.le]

lemma energy_single (hx : Band x) (hh : 0 ≤ H) (ht : 0 ≤ T)
    (hd : H = 0 ∧ T ≤ 442944/1000000 ∨
      H ≤ (13/20:ℝ)^3 ∧ T ≤ 295488/1000000 - (7/20:ℝ)^3) :
    energy x H T ≤ 965/1000 := by
  rcases hd with ⟨h0,hu⟩|⟨hv,hu⟩
  · have he := energy_le hx hh ht (a:=0) (b:=666/1000) (by rw [h0];norm_num)
      (by linarith) (by norm_num) (by norm_num)
    linarith
  · have he := energy_le hx hh ht (a:=525/1000) (b:=503/1000)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    linarith

lemma energy_double (hx : Band x) (hh : 0 ≤ H) (ht : 0 ≤ T)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hH : H ≤ (13/20:ℝ)^2 * u)
    (hT : T ≤ (1-u)*(1-(16/25:ℝ)^2)+u*(1-16/25)^2) :
    energy x H T ≤ 3/2 := by
  have he := energy_le hx hh ht (a:=13/20) (b:=769/1000) (by linarith [hu.2])
    (by linarith [hu.1]) (by norm_num) (by norm_num)
  linarith [hu.1,hu.2]

lemma energy_all (hx : Band x) (hh : 0 ≤ H) (ht : 0 ≤ T) (hH : H + T ≤ 1) :
    energy x H T ≤ 373/100 := by
  have he := energy_le hx hh ht (a:=1) (b:=1) (by linarith) (by linarith)
    (by norm_num) (by norm_num)
  linarith

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
