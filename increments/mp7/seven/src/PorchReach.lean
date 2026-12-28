import PorchEval
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes
open Cubes.Law

variable {s x y : ℝ} {B : Region} {c d : ℕ} {P : Point}
lemma transJ_eq (h : Range s x y) :
    transJ s x y=away s x y^2*Petal.tail (s*y) (adjusted s x y) := by
  have hy := h.hy.1
  have hb := h.away_pos
  unfold transJ Petal.tail adjusted
  field_simp
  ring

lemma transG_eq (h : Range s x y) :
    Petal.gain (s*y) (adjusted s x y) * away s x y =
      8*s^3*x*y*y*Petal.tail (s*y) (adjusted s x y) := by
  have hy := h.hy.1
  have hb := h.away_pos
  unfold Petal.gain
  rw [show 8*adjusted s x y*(s*y)^3*Petal.tail (s*y) (adjusted s x y)*away s x y =
      (8*adjusted s x y*(s*y)^3*away s x y)*Petal.tail (s*y) (adjusted s x y) by ring]
  congr 1
  unfold adjusted
  field_simp

lemma transfer (h : Range s x y) (ha : Law.on B (atP s x y)) (ht : swing B c d=true)
    (hd : 0<(d:ℝ)) : Transfer s x y ((c:ℝ)/d) := by
  have hv := Law.nonneg ha ht
  simp only [L,reach,Law.minus,Law.power,evG,evB,evT,evE,evJ,
    eval,atP,div_mul_cancel₀ _ h.hy.1.ne',Nat.cast_one,Nat.cast_ofNat] at hv
  change 0 ≤ 1000*y^2*leftCost s x y 1 2 c d*transJ s x y -
    heft s x y*J s x y*away s x y^2*(d*y*away s x y-c*x) at hv
  rw [heft_eq h,transJ_eq h,left_eq _ _ _ _ _ _ _ h.wpos zero_lt_one hd,div_one] at hv
  have he : (d:ℝ)*y*away s x y-c*x =
      d*y*away s x y*(1-c/d*adjusted s x y) := by
    have hy := h.hy.1
    have hb := h.away_pos
    unfold adjusted
    field_simp
  rw [he] at hv
  have hh := h.hs.1
  have hx := h.hx.1
  have hy := h.hy.1
  have hb := h.away_pos
  have hw := h.wpos
  unfold Transfer gain
  apply le_of_mul_le_mul_left _ (show 0 < (1000:ℝ)*d*W s x y*away s x y^3 by positivity)
  have h0 := congrArg (fun r => (1000:ℝ)*d*W s x y*away s x y^2*
      guard s x y 2 (c/d)*r) (transG_eq h)
  linarith only [h0,mul_nonneg (mul_nonneg (pow_nonneg hh.le 3) hx.le) hv]

lemma interval (h : Range s x y) (ha : Law.on B (atP s x y))
    (h1 : direct B (fun s _ y => border s y)=true) (h2 : direct B crossing=true) :
    2/3≤s*y ∧ adjusted s x y≤1 := by
  have hv := direct_score h ha h1
  have hw := direct_score h ha h2
  simp only [border,Law.minus,eval,Nat.cast_ofNat] at hv
  simp only [crossing,Law.minus,eval,evB,atP,div_mul_cancel₀ _ h.hy.1.ne'] at hw
  change 0≤3*s*y-2 at hv
  change 0≤y*away s x y-x at hw
  exact ⟨by linarith only [hv],(div_le_one (mul_pos h.hy.1 h.away_pos)).mpr (sub_nonneg.mp hw)⟩

lemma backup (h : Range s x y) (ha : Law.on B (atP s x y))
    (h1 : direct B (fun s _ y => border s y)=true)
    (h2 : direct B crossing=true) (h3 : swing B 11 50=true)
    (h4 : swing B 0 1=true ∨ direct B frontE=true) : Backup s x y := by
  have he := interval h ha h1 h2
  refine ⟨he.1,he.2,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using transfer h ha h3 (by norm_num)
  rcases h4 with h4|h4
  · left
    simpa only [Nat.cast_zero,Nat.cast_one,zero_div] using transfer h ha h4 (by norm_num)
  exact .inr (optE h ha h4)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
