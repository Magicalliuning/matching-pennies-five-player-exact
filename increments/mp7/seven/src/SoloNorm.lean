import SoloRead
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {S : Team} {F G : Kernel} {b : Bool}
  {a d x y h m n A B C U V : ℝ}

def reward (a d : ℝ) (m n : ℝ) := budget a d (1-m) (1-n)
def promise (x y a d h : ℝ) :=
  (1+a)*(1+d)-h*(a*(1+d)/x+d*(1+a)/y-a*d*cost x y)
def power (a m : ℝ) := m*(1+a*(1-m))^2

lemma binary_unit (hf : ∀ z, F z=0 ∨ F z=1) (z : Roll) : F z ∈ Set.Icc (0:ℝ) 1 := by
  rcases hf z with h|h <;> rw [h] <;> norm_num

lemma Study.both (H : Study p t S b F G x y h)
    (hl : Legal a d (1-avg p F) (1-avg p G)) :
    (16*head t p b S F G*Soft.pay t p (!b) S (mix a d F G))^2 ≤
      power a (avg p F)*power d (avg p G) := by
  have hf (z) : pair F G z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (binary_unit H.Xunit z).1 (binary_unit H.Yunit z).1,
      mul_le_one₀ (binary_unit H.Xunit z).2 (binary_unit H.Yunit z).1 (binary_unit H.Yunit z).2⟩
  have hu : Uses (internal S)ᶜ (pair F G) := by
    intro z y he
    rw [pair,pair,H.useX _ _ he,H.useY _ _ he]
  have hv : Uses (internal S)ᶜ (mix a d F G) := by
    intro z y he
    rw [mix,mix,H.useX _ _ he,H.useY _ _ he]
  have hh := two_sides (simple_envelope p hf) (Soft.avg_unit p hf).1 hu
    (mixed_envelope p H.Xunit H.Yunit H.indep hl) (sq_nonneg _) hv H.four t b
  rw [H.indep] at hh
  unfold power head
  unfold budget at hh
  exact hh.trans_eq (by ring)

lemma pay_mix (t : Tab) (p : Bias) (S : Team) (b : Bool) (F G : Kernel) (a d : ℝ) :
    Soft.pay t p (!b) S (mix a d F G) =
      (1+a)*(1+d)*back t p b S - a*(1+d)*crossPay t p b S F
      - d*(1+a)*crossPay t p b S G + a*d*crossPay t p b S (pair F G) := by
  let W := raw t (!b) S
  have he (z : Roll) : mix a d F G z*W z =
      (1+a)*(1+d)*W z - a*(1+d)*(F z*W z)
      - d*(1+a)*(G z*W z) + a*d*(pair F G z*W z) := by
    unfold mix budget pair;ring
  change avg p (fun z => mix a d F G z*W z)=_
  rw [funext he,avg_add,avg_sub,avg_sub,avg_left,avg_left,avg_left,avg_left]
  rfl

lemma Accounts.low (H : Accounts x y A B C U V m n h) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    promise x y a d h*B ≤ (1+a)*(1+d)*B-a*(1+d)*U-d*(1+a)*V+a*d*C := by
  have hx := H.xpos.1
  have hy := H.ypos.1
  have hu : (a*(1+d)/x)*(h*B) = a*(1+d)*U := by
    rw [←H.midX,←mul_assoc,div_mul_cancel₀ _ hx.ne']
  have hv : (d*(1+a)/y)*(h*B) = d*(1+a)*V := by
    rw [←H.midY,←mul_assoc,div_mul_cancel₀ _ hy.ne']
  unfold promise
  linarith only [hu,hv,mul_le_mul_of_nonneg_left H.joint (mul_nonneg ha hd)]

lemma Study.bound (H : Study p t S b F G x y h) (hl : Legal a d (1-avg p F) (1-avg p G))
    (hp : 0 ≤ promise x y a d h) :
    (16*head t p b S F G*back t p b S*promise x y a d h)^2 ≤
      power a (avg p F)*power d (avg p G) := by
  have hu := H.both hl
  rw [pay_mix] at hu
  rw [mul_assoc (16*head _ _ _ _ _ _),mul_comm (back _ _ _ _)]
  have h0 := mul_nonneg (show (0:ℝ)≤16 by norm_num) H.valid.apos.le
  exact (pow_le_pow_left₀ (mul_nonneg h0 (mul_nonneg hp H.valid.bpos.le))
    (mul_le_mul_of_nonneg_left (H.valid.low hl.apos hl.bpos) h0) 2).trans hu

lemma Study.easy (H : Study p t S b F G x y h) :
    128*value 7^2 ≤ 8*(x*y)*span x y := by
  have hl : Legal 0 0 (1-avg p F) (1-avg p G) := by
    have hf := Soft.avg_unit p (binary_unit H.Xunit)
    have hg := Soft.avg_unit p (binary_unit H.Yunit)
    refine ⟨le_rfl,le_rfl,le_rfl,by norm_num,by norm_num,?_⟩
    unfold budget
    linarith only [mul_le_one₀ hf.2 hg.1 hg.2]
  have hh := H.bound hl (by simp [promise])
  simp only [promise,power,zero_mul,mul_zero,zero_div,sub_zero,add_zero,one_pow,mul_one] at hh
  have hf := Soft.avg_unit p (binary_unit H.Xunit)
  have hg := Soft.avg_unit p (binary_unit H.Yunit)
  have h1 : 16*head t p b S F G*back t p b S ≤ 1 :=
    le_of_sq_le_sq (by simpa only [one_pow] using hh.trans (mul_le_one₀ hf.2 hg.1 hg.2)) zero_le_one
  have hn : 0 < x*y := mul_pos H.valid.xpos.1 H.valid.ypos.1
  have hd : 0 < dark x y h := pos_of_mul_pos_left
    ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq H.valid.back) H.valid.bpos.le
  have hv : 128*value 7^2=8*(x*y)*dark x y h*(16*head t p b S F G*back t p b S) := by
    rw [sq]
    conv_lhs => arg 2;arg 1;rw [H.valid.front]
    conv_lhs => arg 2;arg 2;rw [H.valid.back]
    ring
  rw [hv]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ 8*(x*y)*dark x y h) h1).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (off_pos H.valid.xpos H.valid.ypos).le
      H.valid.hpos.1.le)) (by positivity))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
