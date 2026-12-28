import PorchCaps
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

open Cubes Cubes.Law
variable {s x y c u m n : ℝ}

def faceLaw (s x y u v : Law) :=
  (200*(1-s^2)-2*s^2*x*y*(1+u)*(11+89*v)*(1-s))*(2-x)*(5+2*(1-y))*5 -
    polyJ s x y*(25+12*(1-u))*(2-v)*200
def localFace (i j : Bool) := L (fun s x y =>
    faceLaw s x y (if i then y else 1) (if j then x else 1))

set_option maxHeartbeats 1500000 in
theorem face_ok (i j : Bool) : Law.test 320 central (localFace i j)=true := by
  cases i <;> cases j <;> decide +kernel

def flat (s x y u v : ℝ) :=
  (200*(1-s^2)-2*s^2*x*y*(1+u)*(11+89*v)*(1-s))*(2-x)*(5+2*(1-y))*5 -
    J s x y*(25+12*(1-u))*(2-v)*200

lemma near_gate (h : Range s x y) (hg : Near s x y) (i j : Bool) :
    0 ≤ flat s x y (if i then y else 1) (if j then x else 1) := by
  have he : Law.on central (atP s x y) := by
    norm_num [Law.on,central,Petal.Segment.inside,atP]
    have ht := (div_le_one h.hy.1).mpr h.order
    exact ⟨⟨by linarith only [hg.1.1],by linarith only [hg.1.2]⟩,
      ⟨by linarith only [hg.2.1],by linarith only [ht]⟩,
      by linarith only [hg.2.2],by linarith only [h.hy.2]⟩
  have hh := Law.nonneg he (face_ok i j)
  cases i <;> cases j <;>
    simp only [localFace,L,faceLaw,flat,Bool.false_eq_true,↓reduceIte,evJ,Law.minus,Law.power,
      eval,atP,Nat.cast_one,Nat.cast_ofNat,div_mul_cancel₀ _ h.hy.1.ne'] at hh ⊢ <;> exact hh

lemma flat_y (h : Range s x y) (hg : Near s x y) (i : Bool) (hn : n∈Set.Icc x 1) :
    0 ≤ flat s x y (if i then y else 1) n := by
  have hl := near_gate h hg i true
  have hr := near_gate h hg i false
  rcases h.hx.2.eq_or_lt with e|e
  · rw [le_antisymm hn.2 (e.symm.trans_le hn.1)]
    exact hr
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr e)
  simp only [flat,Bool.false_eq_true,↓reduceIte] at *
  linarith only [mul_nonneg (sub_nonneg.mpr hn.2) hl,mul_nonneg (sub_nonneg.mpr hn.1) hr]

lemma flat_ok (h : Range s x y) (hg : Near s x y) (hm : m∈Set.Icc y 1) (hn : n∈Set.Icc x 1) :
    0 ≤ flat s x y m n := by
  have hl := flat_y h hg true hn
  have hr := flat_y h hg false hn
  rcases h.hy.2.eq_or_lt with e|e
  · rw [le_antisymm hm.2 (e.symm.trans_le hm.1)]
    exact hr
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr e)
  simp only [flat,Bool.false_eq_true,↓reduceIte] at *
  linarith only [mul_nonneg (sub_nonneg.mpr hm.2) hl,mul_nonneg (sub_nonneg.mpr hm.1) hr]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
