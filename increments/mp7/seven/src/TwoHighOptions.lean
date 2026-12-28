import TwoHighGrid
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

open Cubes Cubes.Law

def denom (x y s : ℝ) := x+y-x*y-x*y*s
def meanNum (x y s : ℝ) := x*y*theta x y s
def front (x y s : ℝ) := x*y*meanNum x y s
def gain (x y s : ℝ) := 8*front x y s*J x y s
def price (x y s z : ℝ) :=
  (3*denom x y s+5*meanNum x y s-8*denom x y s*z)*(3-(x+y)*s-z)
def slopeX (x y s : ℝ) := 2*(1-x)*front x y s
def slopeY (x y s : ℝ) := x*J x y s
def goal (x : ℝ) := x*(1-x*x)

def Verdict (x y s z : ℝ) :=
  1000*gain x y s≤619*denom x y s ∨
  9000*gain x y s*(1-z)^2≤619*price x y s z ∨
  (slopeX x y s*9*(1-z)^2≤(goal x-slopeY x y s)*price x y s z ∧
    denom x y s*slopeY x y s*denom x y s*9*(1-z)^2≤
      (goal x*denom x y s-slopeX x y s)*price x y s z)

structure Range (x y s : ℝ) : Prop where
  hx : x∈Set.Ioo (0:ℝ) 1
  hy : y∈Set.Ioo (0:ℝ) 1
  hs : s∈Set.Ioc (0:ℝ) 1
  order : x≤y

variable {P : Law → Law → Law → Law → Law} {C : Region}

lemma edges_score (h : Range x y s) (ha : Law.on C (Porch.atP s x y))
    (he : edges C P=true) (hz : z=0 ∨ z=x*s) :
    0≤eval (Porch.atP s x y) (P left (middle*right) right
      (if z=0 then 0 else middle*right*left)) := by
  rw [edges,Bool.and_eq_true] at he
  rcases hz with hz|hz
  · rw [if_pos hz];exact Law.nonneg ha he.1
  rw [if_neg (show z≠0 by rw [hz];exact (mul_pos h.hx.1 h.hs.1).ne')]
  exact Law.nonneg ha he.2

lemma modeEval (h : Range x y s) (hz : z=0 ∨ z=x*s) :
    eval (Porch.atP s x y) (if z=0 then 0 else middle*right*left)=z := by
  rcases hz with hz|hz
  · rw [if_pos hz,hz];simp [eval]
  rw [if_neg (show z≠0 by rw [hz];exact (mul_pos h.hx.1 h.hs.1).ne'),hz]
  simp only [eval,Porch.atP,div_mul_cancel₀ _ h.hy.1.ne']

set_option maxHeartbeats 1000000 in
theorem choose (h : Range x y s) (hz : z=0 ∨ z=x*s) : Verdict x y s z := by
  have hu : Law.on Porch.unit (Porch.atP s x y) := by
    norm_num [Law.on,Porch.unit,Porch.atP,Petal.Segment.inside]
    exact ⟨⟨h.hs.1,h.hs.2⟩,⟨div_pos h.hx.1 h.hy.1,(div_le_one h.hy.1).mpr h.order⟩,
      h.hy.1,h.hy.2.le⟩
  obtain ⟨B,c,ha,hc⟩ := Channel.cover hu cert
  have hm := modeEval h hz
  unfold Porch.atP at hm
  cases c with
  | plain =>
    left
    have ht := Law.nonneg ha hc
    simp only [Porch.L,rawBound,cpD,cpT,cpX,cpU,Channel.pre,Channel.post,Law.minus,eval,
      Porch.atP,div_mul_cancel₀ _ h.hy.1.ne',Nat.cast_one,Nat.cast_ofNat] at ht
    exact sub_nonneg.mp ht
  | taxed =>
    right;left
    have ht := edges_score h ha hc hz
    simp only [weighted,cpG,cpD,cpT,cpX,cpU,Channel.pre,Channel.post,Law.minus,Law.power,
      hm,eval,Porch.atP,div_mul_cancel₀ _ h.hy.1.ne',Nat.cast_one,Nat.cast_ofNat] at ht
    exact sub_nonneg.mp ht
  | slope =>
    right;right
    rw [testAt,Bool.and_eq_true] at hc
    have ht := edges_score h ha hc.1 hz
    have hb := edges_score h ha hc.2 hz
    simp only [slopeA,slopeB,cpA,cpX,cpB,cpV,cpG,cpD,cpU,Channel.pre,Channel.post,
      Law.minus,Law.power,hm,eval,Porch.atP,div_mul_cancel₀ _ h.hy.1.ne',
      Nat.cast_one,Nat.cast_ofNat] at ht hb
    exact ⟨sub_nonneg.mp ht,sub_nonneg.mp hb⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
