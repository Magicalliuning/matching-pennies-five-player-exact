import InfoQuadratic

namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity SignedPair
noncomputable section
variable {n : ℕ} {p : Die n → I} {S : Finset (Fin n)} {t : Table n} {c : ℝ}

def Allows (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (c : ℝ) :=
  let X := col p t S true
  let Y := col p t S false
  let P := post p t S true
  let Q := post p t S false
  let A := gap p P Q (Y/(X+Y))
  let B := contrast P Q
  2*det A B*(X*Y)≤(1+norm B)*(c*(X+Y)-X*Y)

lemma stricter {X Y : ℝ} (hx : 0<X) (hy : 0<Y)
    {a b : Die n → ℝ} (hh : 2*det a b*(X*Y)≤(1+norm b)*(c*(X+Y)-X*Y)) :
    X*Y≤c*(X+Y) ∧ (X*Y=c*(X+Y) → ∀ e, a e=0) := by
  have hc := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg b)
  have hd := (norm_nonneg a).trans (det_lower a b)
  have hl := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd) (mul_pos hx hy).le).trans hh
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hl hc),?_⟩
  intro he e
  have ht : det a b≤0 := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    rw [he,sub_self,mul_zero] at hh
    rw [he]
    linarith only [hh]
  have hsq : a e^2≤norm a :=
    Finset.single_le_sum (s:=Finset.univ) (f:=fun j => a j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  exact sq_eq_zero_iff.mp (le_antisymm (hsq.trans ((det_lower a b).trans ht)) (sq_nonneg _))

theorem ordinary (hx : 0<col p t S true) (hy : 0<col p t S false)
    (h : Allows p t S c) :
    col p t S true*col p t S false ≤ c*(col p t S true+col p t S false) :=
  (stricter hx hy h).1

theorem equality (hx : 0<col p t S true) (hy : 0<col p t S false)
    (h : Allows p t S c)
    (he : col p t S true*col p t S false = c*(col p t S true+col p t S false)) (e : Die n) :
    mix (col p t S false/(col p t S true+col p t S false))
      (marginal (post p t S true) e true) (marginal (post p t S false) e true) = p e :=
  sub_eq_zero.mp ((stricter hx hy h).2 he e)

theorem fail (hn : 2≤n) (hk : n=S.card+2) (ht : Admissible t)
    (hx : 0<col p t S true) (hy : 0<col p t S false) (h : ¬Allows p t S c) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := by
  have hu : c<value n := by
    by_contra! hh
    apply h
    have hv : Allows p t S (value n) := pair_slack hn hk ht hx hy
    unfold Allows at hv ⊢
    dsimp only at hv ⊢
    exact hv.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_right hh (add_pos hx hy).le) le_rfl)
      (add_nonneg zero_le_one (norm_nonneg _)))
  obtain ⟨⟨q,f⟩,he⟩ := (value_attained n).1
  refine ⟨bprofile q f,bprofile_meas _ _,?_⟩
  rw [head_eq,tail_eq]
  exact hu.trans_eq he.symm

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
