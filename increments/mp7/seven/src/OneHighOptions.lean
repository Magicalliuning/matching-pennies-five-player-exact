import ModeExtreme
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}
open TwoHigh (meanNum front slopeX slopeY goal gain)

open FourDim FourDim.Law

def Verdict (x y s h z : ℝ) :=
  2000*gain x y s ≤ 619*(3-h)*massD x y s h 1 ∨
  9000*gain x y s*(1-z)^2≤619*levy x y s h 1 z ∨
  Cross x y s h 1 z

def atP (x y s h : ℝ) := Point.mk s (x/y) y h
variable {P : Law → Law → Law → Law → Law → Law} {C : Region}

lemma evD (p : Point) (s x y h : Law) :
    eval p (polyD s x y h) = massD (eval p x) (eval p y) (eval p s) (eval p h) 1 := by
  simp only [polyD,Law.minus,eval,Nat.cast_one,massD,mul_one]
lemma evG (p : Point) (s x y h z : Law) :
    eval p (polyG s x y h z) = levy (eval p x) (eval p y) (eval p s) (eval p h) 1 (eval p z) := by
  simp only [polyG,polyU,Law.minus,eval,evD,Nat.cast_one,Nat.cast_ofNat,levy,meanNum,theta]
  ring

lemma edges_score (H : Range x y s h) (ha : Law.on C (atP x y s h))
    (he : edges C P=true) (hz : z=0 ∨ z=x*s) :
    0≤eval (atP x y s h) (P left (middle*right) right extra
      (if z=0 then 0 else middle*right*left)) := by
  rw [edges,Bool.and_eq_true] at he
  rcases hz with hz|hz
  · rw [if_pos hz];exact Law.nonneg ha he.1
  rw [if_neg (show z≠0 by rw [hz];exact (mul_pos H.old.hx.1 H.old.hs.1).ne')]
  exact Law.nonneg ha he.2

lemma modeEval (H : Range x y s h) (hz : z=0 ∨ z=x*s) :
    eval (atP x y s h) (if z=0 then 0 else middle*right*left)=z := by
  rcases hz with hz|hz
  · rw [if_pos hz,hz];simp [eval]
  rw [if_neg (show z≠0 by rw [hz];exact (mul_pos H.old.hx.1 H.old.hs.1).ne'),hz]
  simp only [eval,atP,div_mul_cancel₀ _ H.old.hy.1.ne']

set_option maxHeartbeats 1600000 in
theorem choose (H : Range x y s h) (hz : z=0 ∨ z=x*s) : Verdict x y s h z := by
  have hu : Law.on boxR (atP x y s h) := by
    norm_num [Law.on,boxR,atP,Petal.Segment.inside]
    exact ⟨⟨H.old.hs.1,H.old.hs.2⟩,⟨div_pos H.old.hx.1 H.old.hy.1,
      (div_le_one H.old.hy.1).mpr H.old.order⟩,⟨H.old.hy.1,H.old.hy.2.le⟩,H.hpos,H.upper⟩
  obtain ⟨B,c,ha,hc⟩ := FourDim.cover hu certR
  have hm := modeEval H hz
  unfold atP at hm
  cases c with
  | none =>
    have ht := Law.nonneg ha hc
    simp only [map,Law.minus,eval,atP] at ht
    exact (H.low.not_ge (sub_nonneg.mp ht)).elim
  | small =>
    have ht := Law.nonneg ha hc
    simp only [map,Law.minus,eval,atP,Nat.cast_ofNat] at ht
    exfalso;linarith only [ht,H.large]
  | middleH =>
    rw [testAt,Bool.and_eq_true] at hc
    have hf := Law.nonneg ha hc.1
    have ht := Law.nonneg ha hc.2
    simp only [map,Law.minus,eval,atP,Nat.cast_ofNat,Nat.cast_one,
      div_mul_cancel₀ _ H.old.hy.1.ne'] at hf ht
    exfalso;linarith only [ht,H.strict (sub_nonneg.mp hf)]
  | half =>
    left
    have ht := Law.nonneg ha hc
    simp only [map,highPay,evD,polyT,polyX,polyU,polyJ,Law.minus,eval,
      atP,div_mul_cancel₀ _ H.old.hy.1.ne',Nat.cast_one,Nat.cast_ofNat] at ht
    exact sub_nonneg.mp ht
  | low =>
    right;left
    have ht := edges_score H ha hc hz
    simp only [lowPay,evG,polyT,polyX,polyU,polyJ,Law.minus,Law.power,hm,eval,
      atP,div_mul_cancel₀ _ H.old.hy.1.ne',Nat.cast_one,Nat.cast_ofNat] at ht
    exact sub_nonneg.mp ht
  | tangent =>
    right;right
    rw [testAt,Bool.and_eq_true] at hc
    have ht := edges_score H ha hc.1 hz
    have hb := edges_score H ha hc.2 hz
    simp only [testA,testB,polyA,polyX,polyB,polyV,evG,evD,polyU,polyJ,
      Law.minus,Law.power,hm,eval,atP,div_mul_cancel₀ _ H.old.hy.1.ne',
      Nat.cast_one,Nat.cast_ofNat] at ht hb
    exact ⟨sub_nonneg.mp ht,sub_nonneg.mp hb⟩


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
