import PetalShare
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {x y u v m c : ℝ} {p : Bias} {t : Tab} {i : Player} {S : Team}
  {b : Bool} {g : Kernel}

def up (c x : ℝ) := 1-((1-x)/(1-c*x))^2
def cut (c x : ℝ) := 1-c+c*x

lemma cp (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ≤ 1) : 0 < 1-c*x := by
  linarith only [hc.2,mul_le_of_le_one_right hc.1 hx]

lemma up_form (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ≤ 1) :
    up c x=x*(1-c)*(2-(1+c)*x)/(1-c*x)^2 := by
  have h := cp hc hx
  have hd := pow_ne_zero 2 h.ne'
  rw [up,div_pow,eq_div_iff hd,sub_mul,div_mul_cancel₀ _ hd]
  ring

lemma up_ok (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    up c x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨?_,sub_le_self _ (sq_nonneg _)⟩
  rw [up_form hc hx.2]
  exact div_nonneg (mul_nonneg (mul_nonneg hx.1 (by linarith [hc.2]))
    (by linarith only [hx.2,cp hc hx.2])) (sq_nonneg _)

def wingUp (a u : ℝ) := a*(a+2*u)/(a+u)^2

lemma to_up (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hu : 0 ≤ u) :
    up c (1/(1+u))=wingUp (1-c) u := by
  have h0 : 0 < 1-c+u := by linarith [hc.2]
  have h1 : 0 < 1-c*(1/(1+u)) := cp hc ((div_le_one (by positivity)).mpr (by linarith))
  have he : (1-1/(1+u))/(1-c*(1/(1+u)))=u/(1-c+u) := by
    rw [div_eq_div_iff h1.ne' h0.ne']
    field_simp
    ring
  have hd := pow_ne_zero 2 h0.ne'
  rw [up,he,wingUp,div_pow,eq_div_iff hd,sub_mul,div_mul_cancel₀ _ hd]
  ring

lemma up_mono (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    up c (x*y) ≤ up c x*up c y := by
  rcases hx.1.eq_or_lt with h|h
  · rw [←h];simp [up]
  rcases hy.1.eq_or_lt with k|k
  · rw [←k];simp [up]
  obtain ⟨u,hu,he⟩ := Wide.reverse_scale h hx.2
  obtain ⟨v,hv,hf⟩ := Wide.reverse_scale k hy.2
  simp only [zero_mul,add_zero] at he hf
  have hm : x*y=1/(1+(u+v+u*v)) := by
    rw [he,hf,div_mul_div_comm]
    ring_nf
  rw [hm,he,hf,to_up hc (by positivity),to_up hc hu,to_up hc hv]
  let a := 1/2-c
  have ha : 0 ≤ a := sub_nonneg.mpr hc.2
  rw [show 1-c=1/2+a by unfold a;ring,←sub_nonneg]
  unfold wingUp
  field_simp
  ring_nf
  positivity

lemma cut_pos (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : 0 ≤ x) : 0 < cut c x := by
  unfold cut;linarith only [hc.2,mul_nonneg hc.1 hx]

lemma cut_mul (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x≤1) (hy : y≤1) :
    cut c x*cut c y ≤ cut c (x*y) := by
  unfold cut
  linarith only [mul_nonneg (mul_nonneg hc.1 (show 0≤1-c by linarith [hc.2]))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

def shift (p : Bias) (b : Bool) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) (1/2)) : Bias := fun d =>
  Extra.orient b ⟨up c (prob (p d) b),up_ok hc (prob_range _ _)⟩

lemma shift_eq (p : Bias) (b : Bool) (d : Axis) (hc : c ∈ Set.Icc (0:ℝ) (1/2)) :
    prob (shift p b c hc d) b=up c (prob (p d) b) := Extra.orient_face _ _

lemma shift_alt (p : Bias) (b : Bool) (d : Axis) (hc : c ∈ Set.Icc (0:ℝ) (1/2)) :
    cut c (prob (p d) (!b))^2 * prob (shift p b c hc d) (!b)=prob (p d) (!b)^2 := by
  rw [inv_prob,inv_prob,shift_eq,up,sub_sub_cancel,
    show cut c (1-prob (p d) b)=1-c*prob (p d) b by unfold cut;ring,div_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (cp hc (prob_range _ _).2).ne')

lemma raise (p : Bias) (b : Bool) (i : Player) (S : Team) (hc : c ∈ Set.Icc (0:ℝ) (1/2)) :
    up c (comparison p i b S) ≤ comparison (shift p b c hc) i b S := by
  induction S using Finset.induction_on with
  | empty => simp [comparison,up]
  | @insert j S hj ih =>
    unfold comparison
    rw [Finset.prod_insert hj,Finset.prod_insert hj,shift_eq]
    exact (up_mono hc (prob_range _ _) (Soft.cmp_in p b i S)).trans
      (mul_le_mul_of_nonneg_left ih (up_ok hc (prob_range _ _)).1)

lemma dim (p : Bias) (b : Bool) (i : Player) (S : Team) (hc : c ∈ Set.Icc (0:ℝ) (1/2)) :
    comparison p i (!b) S ^ 2 ≤ cut c (comparison p i (!b) S)^2 *
      comparison (shift p b c hc) i (!b) S := by
  induction S using Finset.induction_on with
  | empty => simp [comparison,cut]
  | @insert j S hj ih =>
    let x := prob (p (spoke i j)) (!b)
    let y := comparison p i (!b) S
    let v := prob (shift p b c hc (spoke i j)) (!b)
    let w := comparison (shift p b c hc) i (!b) S
    have hx : x ∈ Set.Icc (0:ℝ) 1 := prob_range _ _
    have hy : y ∈ Set.Icc (0:ℝ) 1 := Soft.cmp_in _ _ _ _
    have hv : 0 ≤ v := prob_nonneg _ _
    have hw : 0 ≤ w := (Soft.cmp_in _ _ _ _).1
    unfold comparison
    rw [Finset.prod_insert hj,Finset.prod_insert hj,mul_pow]
    change x^2*y^2 ≤ cut c (x*y)^2*(v*w)
    have he : (cut c x)^2*v=x^2 := shift_alt _ _ _ _
    have hu := mul_le_mul he.symm.le ih (sq_nonneg _) (mul_nonneg (sq_nonneg _) hv)
    change x^2*y^2 ≤ (cut c x^2*v)*(cut c y^2*w) at hu
    rw [mul_mul_mul_comm,←mul_pow (cut c x) (cut c y)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (cut_pos hc hx.1).le (cut_pos hc hy.1).le) (cut_mul hc hx.2 hy.2) 2)
      (mul_nonneg hv hw))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
