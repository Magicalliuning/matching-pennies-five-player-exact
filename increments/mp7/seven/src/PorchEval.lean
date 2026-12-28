import PorchTree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes
open Cubes.Law

def atP (s x y : ℝ) := Point.mk s (x/y) y
def leftCost (s x y k a c d : ℝ) :=
  k*(d-c*x)*W s x y + a*(1-y)*((d-c)*W s x y+c*(1-x))
def heft (s x y : ℝ) := 1000*W s x y+3500*(1-y)*(1-s*y)
def transJ (s x y : ℝ) :=
  away s x y^2-s^2*x*y*away s x y*(3-s*y)+s^3*x*y*x

variable {s x y : ℝ} {B : Region} {k a c d : ℕ} {f g j : Law} {P : Point}

lemma left_eq (s x y : ℝ) (k a c d : ℝ) (hw : 0<W s x y) (hk : 0<k) (hd : 0<d) :
    leftCost s x y k a c d = k*d*W s x y * guard s x y (a/k) (c/d) := by
  unfold leftCost guard
  field_simp
  unfold W
  ring

lemma heft_eq (h : Range s x y) : heft s x y=1000*W s x y*factor s x y := by
  have hw := h.wpos
  unfold heft factor pen
  field_simp
  ring

lemma evW (P : Point) (f g j : Law) :
    eval P (polyW f g j)=W (eval P f) (eval P g) (eval P j) := by
  simp only [polyW,Law.minus,eval,Nat.cast_one,W]
lemma evJ (P : Point) (f g j : Law) :
    eval P (polyJ f g j)=J (eval P f) (eval P g) (eval P j) := by
  simp only [polyJ,Law.minus,Law.power,eval,Nat.cast_one,Nat.cast_ofNat,J,price]
  ring
lemma evZ (P : Point) (f g j : Law) :
    eval P (polyZ f g j)=gain (eval P f) (eval P g) (eval P j) := by
  simp only [polyZ,Law.power,eval,evJ,gain,Nat.cast_ofNat]
lemma evB (P : Point) (f g j : Law) :
    eval P (polyB f g j)=away (eval P f) (eval P g) (eval P j) := by
  simp only [polyB,Law.minus,Law.power,eval,Nat.cast_one,away]
lemma evG (P : Point) (f g j : Law) (k a c d : ℕ) :
    eval P (polyG f g j k a c d)=leftCost (eval P f) (eval P g) (eval P j) k a c d := by
  simp only [polyG,Law.minus,Law.plus,evW,eval,leftCost,Nat.cast_one]
lemma evE (P : Point) (f g j : Law) :
    eval P (polyE f g j)=heft (eval P f) (eval P g) (eval P j) := by
  simp only [polyE,Law.minus,Law.plus,evW,eval,heft,Nat.cast_one,Nat.cast_ofNat]
lemma evT (P : Point) (f g j : Law) :
    eval P (polyT f g j)=transJ (eval P f) (eval P g) (eval P j) := by
  simp only [polyT,Law.minus,Law.plus,Law.power,evB,eval,transJ,Nat.cast_ofNat]

lemma eNum (P : Point) (n : ℕ) : eval P (num n)=(n:ℝ) := rfl

lemma coordinate (h : Range s x y) :
    eval (atP s x y) (middle*right)=x := div_mul_cancel₀ _ h.hy.1.ne'

lemma direct_score (_h : Range s x y) (ha : Law.on B (atP s x y))
    {r : Law → Law → Law → Law} (ht : direct B r=true) :
    0 ≤ eval (atP s x y) (r left (middle*right) right) := Law.nonneg ha ht

lemma optA (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : direct B frontA=true) :
    Take s x y (2/5) 1 (514/1000) := by
  have he := direct_score h ha ht
  simp only [frontA,Law.minus,eval,Nat.cast_ofNat,Nat.cast_one,evG,evZ,evW,atP,div_mul_cancel₀ _ h.hy.1.ne'] at he
  change 0 ≤ (619:ℝ)*500*leftCost s x y 5 2 1 2-514*5*gain s x y*(1000*W s x y) at he
  rw [left_eq _ _ _ _ _ _ _ h.wpos (by norm_num) (by norm_num)] at he
  unfold Take Petal.target
  apply le_of_mul_le_mul_left _ h.wpos
  linarith only [he]

lemma optB (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : direct B frontB=true) :
    Take s x y (2/5) 1 (Q x) := by
  have he := direct_score h ha ht
  simp only [frontB,Law.minus,Law.power,eval,Nat.cast_ofNat,Nat.cast_one,
    evG,evZ,evW,atP,div_mul_cancel₀ _ h.hy.1.ne'] at he
  change 0 ≤ (619:ℝ)*leftCost s x y 5 2 1 2-5*gain s x y*(1000*W s x y)*(1+(1-x)^2) at he
  rw [left_eq _ _ _ _ _ _ _ h.wpos (by norm_num) (by norm_num)] at he
  unfold Take Q Petal.target
  apply le_of_mul_le_mul_left _ h.wpos
  linarith only [he]

lemma optC (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : direct B frontC=true) :
    Take s x y (3/4) (1067/1000) (514/1000) := by
  have he := direct_score h ha ht
  simp only [frontC,Law.minus,eval,Nat.cast_ofNat,Nat.cast_one,evG,evZ,evW,atP,div_mul_cancel₀ _ h.hy.1.ne'] at he
  change 0 ≤ (619:ℝ)*500*leftCost s x y 4 3 1 2-514*4*gain s x y*(1067*W s x y) at he
  rw [left_eq _ _ _ _ _ _ _ h.wpos (by norm_num) (by norm_num)] at he
  unfold Take Petal.target
  apply le_of_mul_le_mul_left _ h.wpos
  linarith only [he]

lemma optD (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : direct B frontD=true) :
    Take s x y 2 (factor s x y) (514/1000) := by
  have he := direct_score h ha ht
  simp only [frontD,Law.minus,eval,Nat.cast_ofNat,Nat.cast_one,evG,evZ,evE,atP,div_mul_cancel₀ _ h.hy.1.ne'] at he
  change 0 ≤ (619:ℝ)*500*leftCost s x y 1 2 1 2-514*gain s x y*heft s x y at he
  rw [left_eq _ _ _ _ _ _ _ h.wpos (by norm_num) (by norm_num),heft_eq h,div_one] at he
  unfold Take Petal.target
  apply le_of_mul_le_mul_left _ h.wpos
  linarith only [he]

lemma optE (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : direct B frontE=true) :
    gain s x y*factor s x y*(655/1000) ≤ Petal.target*guard s x y 2 0 := by
  have he := direct_score h ha ht
  simp only [frontE,Law.minus,eval,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,evG,evZ,evE,atP,div_mul_cancel₀ _ h.hy.1.ne'] at he
  change 0 ≤ (619:ℝ)*1000*leftCost s x y 1 2 0 1-655*gain s x y*heft s x y at he
  rw [left_eq _ _ _ _ _ _ _ h.wpos (by norm_num) (by norm_num),heft_eq h,div_one,zero_div] at he
  unfold Petal.target
  apply le_of_mul_le_mul_left _ h.wpos
  linarith only [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
