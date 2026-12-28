import PorchOptions
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {i : Player} {S U : Team} {b : Bool} {g : Kernel}
  {x m y z u v c a : ℝ}

def fac (c x : ℝ) := x*(1-c*x)^2/Petal.denum c x
def rate (c x : ℝ) := Real.sqrt (fac c x)

lemma fac_ge (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ fac c x := div_nonneg (mul_nonneg hx.1 (sq_nonneg _)) (Petal.den_pos hc hx.2).le

lemma fac_id (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Petal.up c x*fac c x=x^2 := by
  have h1 := Petal.cp hc hx.2
  have h2 := Petal.den_pos hc hx.2
  rw [Petal.up_form hc hx.2,fac,mul_assoc x (1-c),
    show (1-c)*(2-(1+c)*x)=Petal.denum c x from rfl]
  rw [div_mul_div_comm,div_eq_iff (mul_ne_zero (pow_ne_zero _ h1.ne') h2.ne')]
  ring

lemma rate_sq (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    rate c x^2=fac c x := Real.sq_sqrt (fac_ge hc hx)

lemma rate_nn (c x : ℝ) : 0≤rate c x := Real.sqrt_nonneg _

lemma fac_mono (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x ≤ y) : fac c x ≤ fac c y := by
  have h0 : 0 < 1-c := by linarith only [hc.2]
  have he : 0 ≤ 2-4*c*(x+y)+c*(1+c)*x*y+
      2*c^2*(x^2+x*y+y^2)-c^2*(1+c)*x*y*(x+y)+c*(1+c)*x*y := by
    rcases hx.2.eq_or_lt with e|e
    · have f : y=1 := le_antisymm hy.2 (e ▸ h)
      rw [e,f]
      rcases hc.2.eq_or_lt with g|g
      · rw [g];norm_num
      obtain ⟨w,hw,hw'⟩ := Wedge.rescale hc.1 g
      rw [hw'];field_simp;ring_nf;positivity
    obtain ⟨u,hu,hu'⟩ := Wedge.rescale hx.1 e
    rcases hy.2.eq_or_lt with f|f
    · rw [hu',f]
      rcases hc.2.eq_or_lt with g|g
      · rw [g];field_simp;ring_nf;positivity
      obtain ⟨w,hw,hw'⟩ := Wedge.rescale hc.1 g
      rw [hw'];field_simp;ring_nf;positivity
    obtain ⟨v,hv,hv'⟩ := Wedge.rescale hy.1 f
    rw [hu',hv']
    rcases hc.2.eq_or_lt with g|g
    · rw [g];field_simp;ring_nf;positivity
    obtain ⟨w,hw,hw'⟩ := Wedge.rescale hc.1 g
    rw [hw'];field_simp;ring_nf;positivity
  rw [fac,fac,div_le_div_iff₀ (Petal.den_pos hc hx.2) (Petal.den_pos hc hy.2)]
  unfold Petal.denum
  linarith only [mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h)) he]

lemma up_mono (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x≤y) : Petal.up c x ≤ Petal.up c y := by
  unfold Petal.up
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hy.2) (Petal.cp hc hy.2).le)
  rw [div_le_div_iff₀ (Petal.cp hc hy.2) (Petal.cp hc hx.2)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1-c by linarith only [hc.2])]

lemma primary (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hg : ∀ z, g z∈Set.Icc (0:ℝ) 1)
    (hu : U⊆nbrs i) (p : Bias) (b : Bool) :
    Petal.bill p i b U g ^ 2 ≤
      comparison (Petal.shift p b c hc) i b U*(rate c (avg p g))^2 := by
  have hm := Soft.avg_unit p hg
  have ha := Soft.cmp_in p b i U
  obtain ⟨hv,hb⟩ := Petal.bill_ok p b hu hg
  have hu' : Petal.bill p i b U g ∈ Set.Icc (0:ℝ) 1 := ⟨hv.1,hb.trans hm.2⟩
  rw [rate_sq hc hm,←fac_id hc hu']
  exact mul_le_mul ((up_mono hc hu' ha hv.2).trans (Petal.raise p b i U hc))
    (fac_mono hc hu' hm hb) (fac_ge hc hu') (Soft.cmp_in _ _ _ _).1

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
