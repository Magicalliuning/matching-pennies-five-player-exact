import QuarticPair
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Four Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {r : Triangle} {G : Team} {s : Split}
def pow4 (f : Kernel) : Kernel := fun z => f z^4
def mf (t : Tab) (p : Bias) (b : Bool) (G : Team) := avg p (pow4 (block t p b G))
def loss (t : Tab) (p : Bias) (G : Team) := mf t p true G*mf t p false G
lemma mf_nonneg (t : Tab) (p : Bias) (b : Bool) (G : Team) : 0≤mf t p b G :=
  avg_nonneg (fun _ => pow_nonneg (block_range _ _ _ _ _).1 _) _

lemma binary_fourth {x y : ℝ} (r : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hle : y ≤ x) : (r*x+(1-r)*y)^4 = r^4*x+(1-r^4)*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> linarith only [hle]

lemma block_fourth (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) (z : Roll) :
    pow4 (block t p b {i,j}) z =
      (prob (p (spoke i j)) b)^4 *
        (reply t i (spoke i j) b b z * reply t j (spoke i j) b b z) +
      (1-(prob (p (spoke i j)) b)^4) *
        (reply t i (spoke i j) b (!b) z * reply t j (spoke i j) b (!b) z) := by
  unfold pow4
  rw [pair_reply h]
  exact binary_fourth _ (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
    (binary_mul (reply_bool ht _ _ _ _ _) (reply_bool ht _ _ _ _ _))
    (mul_le_mul (reply_order ht _ _ _ _) (reply_order ht _ _ _ _)
      (face_range _ _).1 (face_range _ _).1)

theorem mf_formula (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) :
    mf t p b {i,j} = val4 (prob (p (spoke i j)) b)
      (stubborn t p i (spoke i j) b) (stubborn t p j (spoke i j) b)
      (stubborn t p i (spoke i j) (!b)) (stubborn t p j (spoke i j) (!b)) := by
  unfold mf
  rw [funext (block_fourth h ht p b),avg_law,pair_reply_aux,reply_product h]
  rfl
where
  pair_reply_aux : avg p (fun z => reply t i (spoke i j) b b z * reply t j (spoke i j) b b z) =
      (1-stubborn t p i (spoke i j) (!b))*(1-stubborn t p j (spoke i j) (!b)) := by
    rw [reply_product h,reply_flip,reply_flip]

lemma sig_fourth (ht : Admissible t) (hij : i≠j) (p : Bias) (b : Bool) :
    mf t p b {i,j}=val4 (sig p ht i (spoke i j) b).p (sig p ht i (spoke i j) b).a
      (sig p ht j (spoke i j) b).a (sig p ht i (spoke i j) b).c
      (sig p ht j (spoke i j) b).c := mf_formula hij ht p b

theorem control (ht : Admissible t) (ha : i≠j) (hl : 1/8 ≤ strength p t i j)
    (hd : 161/200<16*lossSq t p {i,j}) : 256*loss t p {i,j}≤1 := by
  rw [sq_pair ha ht,spoke_symm ha] at hd
  rw [dose_level p ht] at hl
  change 256*(mf t p true {i,j}*mf t p (!true) {i,j})≤1
  rw [sig_fourth ht ha p true,sig_fourth ht ha p (!true),sig_rev,sig_rev,←mul_assoc]
  exact both _ _ rfl hl hd

lemma squeeze {f g h : Kernel} (p : Bias) (hf : ∀ z, 0≤f z) (hr : ReadTwo f g h) :
    (avg p (fun z => f z*g z*h z))^4 ≤ (avg p f)^2*ms p f*
      avg p (pow4 g)*avg p (pow4 h) := by
  let a : Kernel := fun z => Real.sqrt (f z)
  let b : Kernel := fun z => a z*g z*h z
  have he (z) : a z^2=f z := Real.sq_sqrt (hf z)
  have ha : ms p a=avg p f := by rw [ms,funext he]
  have hb : ms p b=avg p (fun z => f z*(g z)^2*(h z)^2) := by
    unfold ms
    congr 1
    funext z
    unfold b
    rw [mul_pow,mul_pow,he]
  have hp : ReadTwo a b (fun _ => 1) := fun _ => .inr (.inr (fun _ _ _ => rfl))
  have hu := triple_sq hp p
  have hh (z) : a z*b z*1=f z*g z*h z := by unfold b;rw [←he];ring
  rw [funext hh,ha,hb,show ms p (fun _ => 1)=1 by simp [ms,avg_one],mul_one] at hu
  have hp' : ReadTwo f (fun z=>g z^2) (fun z=>h z^2) := by
    intro d
    rcases hr d with h|h|h
    · exact .inl h
    · exact .inr (.inl (fun x y he => congrArg (fun z => z^2) (h x y he)))
    exact .inr (.inr (fun x y he => congrArg (fun z => z^2) (h x y he)))
  have h2 := triple_sq hp' p
  have ht (v : Kernel) : ms p (fun z => v z^2)=avg p (pow4 v) := by
    unfold ms pow4
    congr 1;funext z;ring
  rw [ht,ht] at h2
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hu 2,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (avg p f))]

theorem split_fourth (t : Tab) (p : Bias) (s : Split) (b : Bool) :
    winMass t b p ^4 ≤ (avg p (block t p b s.first))^2 * colSq t p s.first b *
      mf t p b s.second * mf t p b s.third := by
  rw [split_payoff t p b s]
  exact squeeze p (fun _ => (block_range _ _ _ _ _).1)
    (dep_groups s.fg s.fl s.gl (block_sees _ _ _ _) (block_sees _ _ _ _) (block_sees _ _ _ _))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Quartic
