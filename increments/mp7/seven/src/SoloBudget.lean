import SoloCov
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

def span (x y : ℝ) := 1-x*y
def off (x y : ℝ) := 2-x-y
def cost (x y : ℝ) := off x y/span x y
def dark (x y h : ℝ) := span x y-off x y*h
def floor (x y : ℝ) := 1-(1-y)^2/span x y
variable {x y A B C U V h w v m n : ℝ}

lemma span_pos (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    0 < span x y := sub_pos.mpr ((mul_le_of_le_one_right hx.1.le hy.2.le).trans_lt hx.2)

lemma off_pos (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    0 < off x y := by unfold off;linarith only [hx.2,hy.2]

lemma floor_eq (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    floor x y = y*cost x y := by
  have h0 := span_pos hx hy
  unfold floor cost
  field_simp
  unfold span off
  ring

lemma floor_unit (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    floor x y ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [floor_eq hx hy]
    exact (mul_pos hy.1 (div_pos (off_pos hx hy) (span_pos hx hy))).le
  · exact sub_le_self _ (div_nonneg (sq_nonneg _) (span_pos hx hy).le)

lemma merge_share (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hA : 0 < A) (hv : v=x*y*A) (hw : v=dark x y h*B)
    (hc : A*(B-C) ≤ v*(A+(B-C))) :
    cost x y*h*B ≤ C := by
  have hp := span_pos hx hy
  apply le_of_mul_le_mul_left _ hp
  rw [cost,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ hp.ne']
  have hh : span x y*(B-C) ≤ v := by
    apply le_of_mul_le_mul_left _ hA
    unfold span
    linarith only [hc,congrArg (fun a => a*(B-C)) hv]
  unfold dark at hw
  linarith only [hh,hw]

lemma floor_lower (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (hh : 0 < h)
    (he : y*V=h*B) (hc : cost x y*h*B ≤ C) (hf : C ≤ m*V) :
    floor x y ≤ m := by
  rw [floor_eq hx hy]
  apply le_of_mul_le_mul_right _ (mul_pos hh hB)
  linarith only [mul_le_mul_of_nonneg_left (hc.trans hf) hy.1.le,
    congrArg (fun a => m*a) he]

structure Accounts (x y A B C U V m n h : ℝ) : Prop where
  xpos : x ∈ Set.Ioo (0:ℝ) 1
  ypos : y ∈ Set.Ioo (0:ℝ) 1
  apos : 0 < A
  bpos : 0 < B
  hpos : h ∈ Set.Ioc (0:ℝ) (x*y)
  front : value 7=x*y*A
  back : value 7=dark x y h*B
  midX : x*U=h*B
  midY : y*V=h*B
  joint : cost x y*h*B ≤ C
  left : floor x y ≤ m
  right : floor y x ≤ n

lemma cost_swap (x y : ℝ) : cost y x=cost x y := by
  unfold cost span off
  rw [show 2-y-x=2-x-y by ring,mul_comm y x]

lemma Accounts.reverse (ha : Accounts x y A B C U V m n h) :
    Accounts y x A B C V U n m h := by
  refine ⟨ha.ypos,ha.xpos,ha.apos,ha.bpos,by rw [mul_comm y x];exact ha.hpos,
    by rw [mul_comm y x];exact ha.front,?_,ha.midY,ha.midX,by rw [cost_swap];exact ha.joint,
    ha.right,ha.left⟩
  rw [ha.back]
  unfold dark span off
  ring

theorem book (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (hU : 0 ≤ U) (hμ : 0 < 1-w) (hw : x*y < w)
    (hi : (1-w)*(B-y*V)=value 7) (hj : (1-w)*(B-x*U)=value 7)
    (hk : (1-w)*((1-x*y)*B) ≤ value 7)
    (h1 : value 7=x*y*A)
    (h2 : value 7=(1-x*y)*B-x*(1-y)*U-y*(1-x)*V)
    (h3 : A*(B-C) ≤ value 7*(A+(B-C)))
    (h4 : C ≤ m*V) (h5 : C ≤ n*U) :
    ∃ h, Accounts x y A B C U V m n h := by
  let h := x*U/B
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have hA := pos_of_mul_pos_right (hv.trans_eq h1) (mul_pos hx.1 hy.1).le
  have hu : x*U=h*B := (div_mul_cancel₀ _ hB.ne').symm
  have hy' : y*V=h*B := by
    have he := mul_left_cancel₀ hμ.ne' (hi.trans hj.symm)
    linarith only [hu,he]
  have hd : value 7=dark x y h*B := by
    unfold dark span off
    linarith only [h2,hu,hy',congrArg (fun a => y*a) hu,congrArg (fun a => x*a) hy']
  have hh : 0 < h := by
    have hn : 0 ≤ h := div_nonneg (mul_nonneg hx.1.le hU) hB.le
    by_contra! hh
    have he : h=0 := le_antisymm hh hn
    rw [he,zero_mul] at hu
    rw [hu,sub_zero] at hj
    rw [he,dark,span,mul_zero,sub_zero] at hd
    linarith only [hj,hd,mul_lt_mul_of_pos_right hw hB]
  have hh' : h ≤ x*y := by
    apply le_of_mul_le_mul_right _ hB
    have hh0 := le_of_mul_le_mul_left (hk.trans_eq hj.symm) hμ
    linarith only [hh0,hu]
  have hc := merge_share hx hy hA h1 hd h3
  exact ⟨h,hx,hy,hA,hB,⟨hh,hh'⟩,h1,hd,hu,hy',hc,floor_lower hx hy hB hh hy' hc h4,
    floor_lower hy hx hB hh hu (by rw [cost_swap];exact hc) h5⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
