import InfoWeightedIff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {s r x : ℝ} {n : ℕ}

def correction (s x : ℝ) :=
  -s*Real.log x-(1-s)*Real.log (1-x)-2*(x-s)^2

lemma slope (s : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) :
    HasDerivAt (correction s) ((x-s)*(2*x-1)^2/(x*(1-x))) x := by
  have h0 := hx.1.ne'
  have h1 := (sub_pos.mpr hx.2).ne'
  have hl := (Real.hasDerivAt_log h0).const_mul (-s)
  have hr := (((hasDerivAt_id' x).const_sub 1).log h1).const_mul (1-s)
  have hd := (((hasDerivAt_id' x).sub_const s).pow 2).const_mul 2
  have he : (x-s)*(2*x-1)^2/(x*(1-x)) =
      -s*x⁻¹-(1-s)*(-1/(1-x))-2*(↑(2:ℕ)*(x-s)^(2-1:ℕ)*1) := by
    norm_num
    field_simp
    ring
  rw [he]
  exact (hl.sub hr).sub hd

lemma ordered (hs : 0≤s) (he : s≤r) (hr : r<1) :
    2*(s-r)^2≤kl (binaryLaw s) (binaryLaw r) := by
  have hc : ContinuousOn (correction s) (Set.Icc s r) := by
    have h1 : ContinuousOn (fun x : ℝ => -s*Real.log x) (Set.Icc s r) := by
      rcases hs.eq_or_lt with hx|hx
      · rw [←hx];simp;exact continuousOn_const
      exact continuousOn_const.mul (continuousOn_id.log fun _ h => (hx.trans_le h.1).ne')
    have h2 : ContinuousOn (fun x : ℝ => Real.log (1-x)) (Set.Icc s r) :=
      (continuousOn_const.sub continuousOn_id).log fun _ h =>
        (sub_pos.mpr (h.2.trans_lt hr)).ne'
    exact (h1.sub (continuousOn_const.mul h2)).sub (by fun_prop)
  have hm : MonotoneOn (correction s) (Set.Icc s r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => (x-s)*(2*x-1)^2/(x*(1-x)))
      (convex_Icc _ _) hc ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (slope s (x:=x) ⟨hs.trans_lt hx.1,hx.2.trans hr⟩).hasDerivWithinAt
    intro x hx
    rw [interior_Icc] at hx
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sq_nonneg _))
      (mul_nonneg (hs.trans hx.1.le) (sub_nonneg.mpr (hx.2.trans hr).le))
  have hh := hm (show s∈Set.Icc s r from ⟨le_rfl,he⟩) ⟨he,le_rfl⟩ he
  rw [binary_kl]
  unfold bitEntropy mix
  unfold correction at hh
  linarith only [hh]

theorem pinsker (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Icc (0:ℝ) 1)
    (hh : Supported (binaryLaw s) (binaryLaw r)) :
    2*(s-r)^2≤kl (binaryLaw s) (binaryLaw r) := by
  rcases lt_trichotomy s r with he|he|he
  · have hu : 0<binaryLaw r false := hh false (sub_pos.mpr (he.trans_le hr.2))
    exact ordered hs.1 he.le (sub_pos.mp hu)
  · subst r;simp [kl]
  have hu : 0<binaryLaw r true := hh true (hr.1.trans_lt he)
  have h := ordered (sub_nonneg.mpr hs.2) (sub_le_sub_left he.le 1)
    (sub_lt_self (1:ℝ) (show 0<r from hu))
  rw [binary_kl,sub_sub_cancel] at h
  rw [binary_kl]
  unfold bitEntropy mix at h ⊢
  rw [sub_sub_cancel] at h
  linarith only [h]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
