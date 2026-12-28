import WedgeNum
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
open Wedge
noncomputable section

variable {t : Tab} {p : Bias} {d : Axis} {i j : Player}

lemma inv_prob (p : I) (b : Bool) : prob p (!b) = 1-prob p b := by
  cases b <;> simp [prob]

lemma stubborn_sum (ht : Admissible t) (p : Bias) (i : Player) (d : Axis) (b : Bool) :
    stubborn t p i d b + stubborn t p i d (!b) ≤ 1 := by
  have h := avg_mono p (reply_order ht i d b)
  rw [reply_flip] at h
  unfold stubborn at *
  linarith only [h]

def sig (p : Bias) (ht : Admissible t) (i : Player) (d : Axis) (b : Bool) : Signal where
  p := prob (p d) b
  a := stubborn t p i d b
  m := 1 - stubborn t p i d b - stubborn t p i d (!b)
  c := stubborn t p i d (!b)
  hp := prob_range _ _
  ha := stubborn_nonneg _ _ _ _ _
  hm := by linarith only [stubborn_sum ht p i d b]
  hc := stubborn_nonneg _ _ _ _ _
  sum := by ring

lemma sig_rev (p : Bias) (ht : Admissible t) (i : Player) (d : Axis) (b : Bool) :
    sig p ht i d (!b) = (sig p ht i d b).rev := by
  have he : 1-stubborn t p i d (!b)-stubborn t p i d b =
      1-stubborn t p i d b-stubborn t p i d (!b) := by ring
  simp [sig,Signal.rev,inv_prob,he]

def responseAt (t : Tab) (i : Player) (d : Axis) (b : Bool) (u : Roll) (x : Bool) :=
  reply t i d b (dye b x) u

lemma response_order (ht : Admissible t) (i : Player) (d : Axis) (b : Bool) (u : Roll) :
    responseAt t i d b u false ≤ responseAt t i d b u true := by
  unfold responseAt
  rw [show dye b false=(!b) by cases b <;> rfl,show dye b true=b by cases b <;> rfl]
  exact reply_order ht _ _ _ _

lemma integrate_bit {d : Axis} (p : Bias) (b : Bool) (f : Bool → Kernel)
    (h : ∀ c, Ignores (f c) d) :
    avg p (fun z => f (dye b (z d)) z) = avg p (fun z => bern (prob (p d) b) (fun c => f c z)) := by
  rw [bern_pull p d b f h]
  unfold bern
  rw [avg_law]

lemma single_cylinder (t : Tab) (p : Bias) (i j : Player) (b : Bool) :
    cylinder t p i b {j} = prob (p (spoke i j)) b * (1-stubborn t p i (spoke i j) (!b)) := by
  let d := spoke i j
  have he (z : Roll) : event t i b {j} z =
      (if dye b (z d) then reply t i d b b z else 0) := by
    unfold event
    rw [Finset.prod_singleton]
    by_cases hx : z d=b
    · change face b (output t i z) * lamp d b z = _
      unfold lamp
      rw [hx,if_pos rfl,mul_one,show dye b b=true by cases b <;> rfl]
      simp only [reply,↓reduceIte,← hx,Function.update_eq_self]
    · have hh : dye b (z d) = false := by cases b <;> cases hh : z d <;> simp_all [dye]
      change face b (output t i z) * lamp d b z = _
      simp [lamp,hx,hh]
  have hf (c : Bool) : Ignores (fun z => if c then reply t i d b b z else 0) d := by
    intro z y hy
    have hu : Function.update z d b = Function.update y d b := by
      funext j
      by_cases h : j=d
      · subst j; simp
      · simp [h,hy j h]
    simp only [reply,hu]
  unfold cylinder
  rw [funext he,bern_pull p d b (fun c z => if c then reply t i d b b z else 0) hf]
  simp only [bern,Bool.false_eq_true,↓reduceIte,avg_const,mul_zero,zero_add]
  rw [reply_flip]

lemma Vote.large (h : Vote t p i j) (ht : Admissible t)
    (hk : 16 < 27*(productScore p t)^2) :
    (sig p ht i (spoke i j) true).Large := by
  have he := h.2
  rw [single_cylinder,single_cylinder] at he
  simp only [Signal.Large,sig,prob,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at he ⊢
  linarith only [he,hk]

def constLine (x : ℝ) : Bool → ℝ := fun _ => x

lemma status_sum (p : Bias) (ht : Admissible t) (i : Player) (d : Axis)
    (b : Bool) (F : (Bool → ℝ) → ℝ) :
    avg p (fun z => F (responseAt t i d b z)) =
      (sig p ht i d b).a * F (constLine 1) +
      (sig p ht i d b).m * F flag + (sig p ht i d b).c * F (constLine 0) := by
  let X := fun z => responseAt t i d b z false
  let Y := fun z => responseAt t i d b z true
  have hs (z : Roll) : F (responseAt t i d b z) =
      F (constLine 1)*X z + F flag*(Y z-X z) + F (constLine 0)*(1-Y z) := by
    have hx : X z = 0 ∨ X z=1 := reply_bool ht _ _ _ _ _
    have hy : Y z = 0 ∨ Y z=1 := reply_bool ht _ _ _ _ _
    have hxy : X z ≤ Y z := response_order ht _ _ _ _
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · have he : responseAt t i d b z = constLine 0 := by funext a;cases a;exact hx;exact hy
      rw [he,hx,hy];ring
    · have he : responseAt t i d b z = flag := by funext a;cases a;exact hx;exact hy
      rw [he,hx,hy];ring
    · linarith only [hx,hy,hxy]
    · have he : responseAt t i d b z = constLine 1 := by funext a;cases a;exact hx;exact hy
      rw [he,hx,hy];ring
  have hX : avg p X = stubborn t p i d b := by
    unfold X responseAt
    rw [show dye b false=(!b) by cases b <;> rfl]
    rfl
  have hY : avg p Y = 1-stubborn t p i d (!b) := by
    unfold Y responseAt
    rw [show dye b true=b by cases b <;> rfl]
    exact reply_flip t p i d b
  rw [show (fun z => F (responseAt t i d b z)) = _ from funext hs,
    avg_add,avg_law,avg_left,avg_sub,avg_compl,hX,hY]
  simp only [sig]
  ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
