import Disjoint

/-! Exact third moments of a pair, with an explicit nonzero tolerance
for responses to the other five incident bits at either player. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {i j k : Player} {d : Axis} {p : Bias} {t : Tab}

def reply (t : Tab) (i : Player) (d : Axis) (b c : Bool) (z : Roll) :=
  face b (output t i (Function.update z d c))

def stubborn (t : Tab) (p : Bias) (i : Player) (d : Axis) (b : Bool) :=
  avg p (reply t i d b (!b))

lemma stubborn_nonneg (t : Tab) (p : Bias) (i : Player) (d : Axis) (b : Bool) :
    0 ≤ stubborn t p i d b := avg_nonneg (fun _ => (face_range _ _).1) _

lemma reply_flip (t : Tab) (p : Bias) (i : Player) (d : Axis) (b : Bool) :
    avg p (reply t i d b b) = 1 - stubborn t p i d (!b) := by
  unfold stubborn
  rw [← avg_compl]
  congr 1
  funext z
  cases b <;> simp [reply,face]

lemma reply_uses (h : i ≠ j) (t : Tab) (k : Player) (b c : Bool) :
    Uses (extAt {i,j} k) (reply t k (spoke i j) b c) := by
  intro z y he
  unfold reply output
  congr 2
  funext a
  by_cases ha : a.val = spoke i j
  · simp [ha]
  · have hx : a.val ∈ extAt {i,j} k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property,by simp [pair_internal h,ha]⟩
    simp [ha,he _ hx]

lemma reply_product (h : i ≠ j) (t : Tab) (p : Bias) (b c : Bool) :
    avg p (fun z => reply t i (spoke i j) b c z * reply t j (spoke i j) b c z) =
      avg p (reply t i (spoke i j) b c) * avg p (reply t j (spoke i j) b c) :=
  (reply_uses h t i b c).indep (reply_uses h t j b c)
    (ext_disjoint (by simp) (by simp) h) p

lemma avg_bit (p : Bias) (d : Axis) (f : Bool → ℝ) (b : Bool) :
    avg p (fun x => f (x d)) = prob (p d) b * f b + (1-prob (p d) b) * f (!b) := by
  have he (x : Roll) : f (x d) = f b * lamp d b x + f (!b) * (1-lamp d b x) := by
    cases h : x d <;> cases b <;> simp [lamp,h]
  rw [show (fun x => f (x d)) =
      (fun x => f b*lamp d b x+f (!b)*(1-lamp d b x)) from funext he,avg_law,avg_compl,lamp_mass]
  ring

lemma pair_reply (h : i ≠ j) (t : Tab) (p : Bias) (b : Bool) (z : Roll) :
    block t p b {i,j} z =
      prob (p (spoke i j)) b * (reply t i (spoke i j) b b z * reply t j (spoke i j) b b z) +
      (1-prob (p (spoke i j)) b) *
        (reply t i (spoke i j) b (!b) z * reply t j (spoke i j) b (!b) z) := by
  unfold block raw
  simp only [patch_pair h, Finset.prod_insert (by simp [h] : i ∉ ({j} : Team)),
    Finset.prod_singleton]
  exact avg_bit p (spoke i j)
    (fun c => reply t i (spoke i j) b c z * reply t j (spoke i j) b c z) b

lemma reply_order (ht : Admissible t) (k : Player) (d : Axis) (b : Bool) (z : Roll) :
    reply t k d b (!b) z ≤ reply t k d b b z := by
  have h : output t k (Function.update z d false) ≤ output t k (Function.update z d true) := by
    apply mono_output ht
    intro e
    by_cases he : e=d
    · subst e; simp
    · simp [he]
  cases b
  · exact sub_le_sub_left
      (show (output t k (Function.update z d false):ℝ) ≤
        (output t k (Function.update z d true):ℝ) from h) 1
  · exact h

lemma reply_bool (ht : Admissible t) (k : Player) (d : Axis) (b c : Bool) (z : Roll) :
    reply t k d b c z = 0 ∨ reply t k d b c z = 1 := by
  have hh : output t k (Function.update z d c) = 0 ∨ output t k (Function.update z d c) = 1 :=
    ht.2 k _
  rcases hh with he|he <;> cases b <;> simp [reply,face,he]

lemma binary_mul {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x*y = 0 ∨ x*y = 1 := by rcases hx with rfl|rfl <;> simp [hy]

lemma binary_cube {x y : ℝ} (r : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hle : y ≤ x) : (r*x+(1-r)*y)^3 = r^3*x+(1-r^3)*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> linarith only [hle]

lemma block_cube (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) (z : Roll) :
    cube (block t p b {i,j}) z =
      (prob (p (spoke i j)) b)^3 *
        (reply t i (spoke i j) b b z * reply t j (spoke i j) b b z) +
      (1-(prob (p (spoke i j)) b)^3) *
        (reply t i (spoke i j) b (!b) z * reply t j (spoke i j) b (!b) z) := by
  unfold cube
  rw [pair_reply h]
  exact binary_cube _ (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
    (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
    (mul_le_mul (reply_order ht _ _ _ _) (reply_order ht _ _ _ _)
      (face_range _ _).1 (face_range _ _).1)

def pairExpr (r a b c d : ℝ) := r^3 * ((1-c)*(1-d)) + (1-r^3)*(a*b)

theorem mp_formula (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) :
    mp t p b {i,j} = pairExpr (prob (p (spoke i j)) b)
      (stubborn t p i (spoke i j) b) (stubborn t p j (spoke i j) b)
      (stubborn t p i (spoke i j) (!b)) (stubborn t p j (spoke i j) (!b)) := by
  unfold mp
  rw [funext (block_cube h ht p b),avg_law,pair_reply_aux,reply_product h]
  rfl
where
  pair_reply_aux : avg p (fun z => reply t i (spoke i j) b b z * reply t j (spoke i j) b b z) =
      (1-stubborn t p i (spoke i j) (!b))*(1-stubborn t p j (spoke i j) (!b)) := by
    rw [reply_product h,reply_flip,reply_flip]

def PairLimit (r x y : ℝ) : Prop := (1+r+2*r^2)*(x*y) ≤ r^2*(x+y)

lemma pair_limit {r a b c d : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (h1 : PairLimit r a b) (h2 : PairLimit (1-r) c d) :
    MomentPair (pairExpr r a b c d) (pairExpr (1-r) c d a b) r := by
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  unfold MomentPair pairExpr
  unfold PairLimit at h1 h2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 (pow_nonneg hr1.le 3),
    mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0.le 3)]

lemma limit_of_each {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1+r+2*r^2)*x ≤ 2*r^2) (h' : (1+r+2*r^2)*y ≤ 2*r^2) :
    PairLimit r x y := by
  unfold PairLimit
  linarith only [mul_le_mul_of_nonneg_right h hy,mul_le_mul_of_nonneg_right h' hx]

lemma pair_limit_fifth {r x y : ℝ} (hr : (9/20:ℝ) ≤ r)
    (hx : x ∈ Set.Icc (0:ℝ) (1/5)) (hy : y ∈ Set.Icc (0:ℝ) (1/5)) :
    PairLimit r x y := by
  have he (z : ℝ) (hz : z ≤ 1/5) : (1+r+2*r^2)*z ≤ 2*r^2 := by
    have hr0 : 0 < r := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+r+2*r^2 by positivity),
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 8*r+8*(9/20)-1 by linarith)]
  exact limit_of_each hx.1 hy.1 (he x hx.2) (he y hy.2)

def Paired (p : Bias) (t : Tab) (i j : Player) : Prop :=
  i ≠ j ∧ 0 < (p (spoke i j):ℝ) ∧ (p (spoke i j):ℝ) < 1 ∧
  ∀ b, PairLimit (prob (p (spoke i j)) b)
    (stubborn t p i (spoke i j) b) (stubborn t p j (spoke i j) b)

theorem Paired.cert (hh : Paired p t i j) (ht : Admissible t) (b : Bool) :
    PairOK t p b {i,j} := by
  obtain ⟨hne,h0,h1,h⟩ := hh
  have hcomp : prob (p (spoke i j)) (!b) = 1-prob (p (spoke i j)) b := by
    cases b <;> simp [prob]
  have hr : prob (p (spoke i j)) b ∈ Set.Ioo (0:ℝ) 1 := by
    cases b
    · exact ⟨sub_pos.mpr h1,sub_lt_self _ h0⟩
    · exact ⟨h0,h1⟩
  apply pair_tangent (mp_nonneg _ _ _ _) (mp_nonneg _ _ _ _) hr
  rw [mp_formula hne ht,mp_formula hne ht,Bool.not_not,hcomp]
  have hu := h (!b)
  rw [hcomp] at hu
  exact pair_limit hr (h b) hu

theorem paired_fifth (hne : i ≠ j)
    (hp : (p (spoke i j):ℝ) ∈ Set.Icc (9/20:ℝ) (11/20))
    (hi : ∀ b, stubborn t p i (spoke i j) b ≤ 1/5)
    (hj : ∀ b, stubborn t p j (spoke i j) b ≤ 1/5) : Paired p t i j := by
  refine ⟨hne,by linarith [hp.1],by linarith [hp.2],fun b => ?_⟩
  apply pair_limit_fifth _ ⟨stubborn_nonneg _ _ _ _ _,hi b⟩ ⟨stubborn_nonneg _ _ _ _ _,hj b⟩
  cases b <;> unfold prob <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith [hp.1,hp.2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
