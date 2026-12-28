import SoftCenter
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def boost (x : ℝ) := x*(1+(1-x)/9)
def cut (x : ℝ) := x*(8+x)/9
def fee (x : ℝ) := (5+4*x)/9

variable {x y : ℝ} {S T : Team} {i : Player} {p : Bias} {b : Bool}

lemma fee_nn (hx : 0≤x) : 0 ≤ fee x := by unfold fee;positivity
lemma cut_nn (hx : 0≤x) : 0 ≤ cut x := by unfold cut;positivity
lemma boost_nn (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ boost x := by
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  unfold boost;positivity
lemma switch_side (x : ℝ) : 1-boost x=cut (1-x) := by unfold cut boost;ring
lemma boost_ok (hx : x ∈ Set.Icc (0:ℝ) 1) : boost x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨boost_nn hx,sub_nonneg.mp (by rw [switch_side];exact cut_nn (sub_nonneg.mpr hx.2))⟩

lemma boost_mul (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    boost (x*y) ≤ boost x * boost y := by
  unfold boost
  linarith only [mul_nonneg (mul_nonneg hx.1 hy.1)
    (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))]

lemma fee_mul (hx : x ≤ 1) (hy : y ≤ 1) : fee x * fee y ≤ fee (x*y) := by
  unfold fee
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

lemma cost_fee (hx : 0 ≤ x) : x^2 ≤ (fee x)^2*cut x := by
  unfold fee cut
  linarith only [mul_nonneg (mul_nonneg hx (sq_nonneg (1-x)))
    (show 0 ≤ 200+16*x by positivity)]

def tilt (p : Bias) (b : Bool) : Bias := fun d =>
  Extra.orient b ⟨boost (prob (p d) b),boost_ok (prob_range _ _)⟩

lemma tilted (p : Bias) (b : Bool) (d : Axis) :
    prob (tilt p b d) b=boost (prob (p d) b) := Extra.orient_face _ _
lemma tilted_other (p : Bias) (b : Bool) (d : Axis) :
    prob (tilt p b d) (!b)=cut (prob (p d) (!b)) := by
  rw [inv_prob,tilted,switch_side,inv_prob]

lemma cmp_in (p : Bias) (b : Bool) (i : Player) (S : Team) :
    comparison p i b S ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => prob_nonneg _ _,
    Finset.prod_le_one (fun _ _ => prob_nonneg _ _) (fun _ _ => (prob_range _ _).2)⟩

lemma lift_pos (p : Bias) (b : Bool) (i : Player) (S : Team) :
    boost (comparison p i b S) ≤ comparison (tilt p b) i b S := by
  induction S using Finset.induction_on with
  | empty => norm_num [boost,comparison]
  | @insert j S hj ih =>
    unfold comparison at ih ⊢
    rw [Finset.prod_insert hj,Finset.prod_insert hj,tilted]
    exact (boost_mul (prob_range _ _) (cmp_in p b i S)).trans
      (mul_le_mul_of_nonneg_left ih (boost_nn (prob_range _ _)))

lemma lift_neg (p : Bias) (b : Bool) (i : Player) (S : Team) :
    comparison p i (!b) S ^ 2 ≤ fee (comparison p i (!b) S)^2 *
      comparison (tilt p b) i (!b) S := by
  induction S using Finset.induction_on with
  | empty => norm_num [fee,comparison]
  | @insert j S hj ih =>
    let x := prob (p (spoke i j)) (!b)
    let y := comparison p i (!b) S
    let z := comparison (tilt p b) i (!b) S
    have hx : x ∈ Set.Icc (0:ℝ) 1 := prob_range _ _
    have hy : y ∈ Set.Icc (0:ℝ) 1 := cmp_in _ _ _ _
    have hz : 0 ≤ z := (cmp_in _ _ _ _).1
    unfold comparison
    rw [Finset.prod_insert hj,Finset.prod_insert hj,tilted_other,mul_pow]
    change x^2*y^2 ≤ fee (x*y)^2*(cut x*z)
    have hu := mul_le_mul (cost_fee hx.1) ih (sq_nonneg _) (mul_nonneg (sq_nonneg _) (cut_nn hx.1))
    change x^2*y^2 ≤ (fee x^2*cut x)*(fee y^2*z) at hu
    rw [mul_mul_mul_comm,←mul_pow (fee x) (fee y)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (fee_nn hx.1) (fee_nn hy.1)) (fee_mul hx.2 hy.2) 2)
      (mul_nonneg (cut_nn hx.1) hz))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Soft
