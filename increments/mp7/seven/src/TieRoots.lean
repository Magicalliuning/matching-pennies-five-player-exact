import WingNetwork
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
open Filter Topology
noncomputable section
variable {a b c x : ℝ}

def roots (a b c : ℝ) : Finset ℝ :=
  if a=0 then {-c/b}
  else {(-b+Real.sqrt (b^2-4*a*c))/(2*a),(-b-Real.sqrt (b^2-4*a*c))/(2*a)}

lemma roots_size (a b c : ℝ) : (roots a b c).card≤2 := by
  unfold roots
  split
  · simp
  exact Finset.card_le_two

lemma roots_mem (h : a*x^2+b*x+c=0) (hu : a≠0 ∨ b≠0 ∨ c≠0) :
    x∈roots a b c := by
  unfold roots
  split
  · next ha =>
    have hb : b≠0 := by
      intro he
      exact hu.resolve_left (not_not.mpr ha) |>.resolve_left (not_not.mpr he)
        <| (by simpa [ha,he] using h)
    rw [Finset.mem_singleton,eq_div_iff hb]
    rw [ha] at h
    linarith only [h]
  next ha =>
    have he : b^2-4*a*c=(2*a*x+b)^2 := by linarith only [congrArg (fun t => a*t) h]
    rw [Finset.mem_insert,Finset.mem_singleton,he,Real.sqrt_sq_eq_abs]
    rcases le_total 0 (2*a*x+b) with hl|hl
    · left
      rw [abs_of_nonneg hl,eq_div_iff (by positivity : (2:ℝ)*a≠0)]
      ring
    right
    rw [abs_of_nonpos hl,eq_div_iff (by positivity : (2:ℝ)*a≠0)]
    ring

lemma peak {f r : ℝ → ℝ} (hf : Continuous f) (hr : Continuous r)
    (hx : x∈Set.Icc (0:ℝ) 1) (hm : r x≤0) (hp : 0<f x) :
    ∃ y∈Set.Icc (0:ℝ) 1, r y≤0 ∧ 0<f y ∧
      (y=0 ∨ y=1 ∨ r y=0 ∨ IsLocalMax f y) := by
  let U := Set.Icc (0:ℝ) 1 ∩ {y | r y ≤ 0}
  have hu : IsCompact U := isCompact_Icc.inter_right (isClosed_le hr continuous_const)
  have hxu : x∈U := ⟨hx,hm⟩
  obtain ⟨y,hy,hh⟩ := hu.exists_isMaxOn ⟨x,hxu⟩ hf.continuousOn
  refine ⟨y,hy.1,hy.2,hp.trans_le (hh hxu),?_⟩
  rcases hy.1.1.eq_or_lt with h0|h0
  · exact .inl h0.symm
  rcases hy.1.2.eq_or_lt with h1|h1
  · exact .inr (.inl h1)
  rcases (show r y≤0 from hy.2).eq_or_lt with he|he
  · exact .inr (.inr (.inl he))
  right;right;right
  apply hh.isLocalMax
  exact Filter.inter_mem (Icc_mem_nhds h0 h1)
    (((hr.continuousAt (x:=y)).eventually_lt continuousAt_const he).mono fun _ h => h.le)

structure Line where
  h : ℝ
  d : ℝ

def Line.atT (l : Line) (x : ℝ) := l.h + l.d*x
lemma Line.diff (l : Line) (x : ℝ) : HasDerivAt l.atT l.d x := by
  unfold Line.atT
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul l.d).const_add l.h)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool.Ties
