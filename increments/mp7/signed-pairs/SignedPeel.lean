import SignedRealize

/-! Repeated deletion with a single bias for all detached pairs. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)}

lemma tangent (k : ℕ) {x z : ℝ} (hx : 0≤x) (hz : 0≤z) :
    x^k*(((k:ℝ)+1)*z-k*x)≤z^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ z (k+1),pow_succ x k]
    linarith only [mul_le_mul_of_nonneg_right ih hz,
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤k+1) (pow_nonneg hx k)) (sq_nonneg (z-x))]

theorem equalize (a c : I) (k : ℕ) :
    ∃ u : I, ∀ b : Bool, (prob a b)^k*prob c b ≤ (prob u b)^(k+1) := by
  let u : I := ⟨((k:ℝ)*a+c)/(k+1),
    div_nonneg (add_nonneg (mul_nonneg (by positivity) a.property.1) c.property.1) (by positivity),
    (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by
      linarith only [mul_le_of_le_one_right (by positivity : (0:ℝ)≤k) a.property.2,c.property.2])⟩
  have he : ((k:ℝ)+1)*u=k*a+c := mul_div_cancel₀ _ (by positivity)
  refine ⟨u,fun b => ?_⟩
  have hh : ((k:ℝ)+1)*prob u b-k*prob a b=prob c b := by
    cases b <;> simp only [prob,Bool.false_eq_true,↓reduceIte] <;> linarith only [he]
  exact hh ▸ tangent k (prob_nonneg a b) (prob_nonneg u b)

def terminal (p : Die n → I) (t : Table n) (S : Finset (Fin n)) : Prop :=
  ∀ (i j : Fin n) (A : Finset (Fin n)), i≠j → i∉A → j∉A →
    S=insert i (insert j A) → ¬passes p t A i j

theorem peel (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (a : I) (k : ℕ)
    (hc : n=S.card+2*k) :
    ∃ (U : Finset (Fin n)) (r : I) (m : ℕ), U⊆S ∧ n=U.card+2*m ∧
      terminal p t U ∧ product p t S ≤ product p t U ∧
      ∀ b, prob a b ^ k*col p t S b ≤ prob r b ^ m*col p t U b := by
  by_cases h : terminal p t S
  · exact ⟨S,a,k,Finset.Subset.refl _,hc,h,le_rfl,fun _ => le_rfl⟩
  unfold terminal at h
  push Not at h
  obtain ⟨i,j,A,hij,hi,hj,hs,hp⟩ := h
  have hcard : S.card=A.card+1+1 := by
    rw [hs,Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj]
  obtain ⟨c,hc'⟩ := (passes_iff p t hij hi hj).mp hp
  obtain ⟨u,hu⟩ := equalize a c k
  obtain ⟨U,r,m,hU,hsize,hT,hk,hdom⟩ := peel p t A u (k+1) (by omega)
  have hA : A⊆S := by rw [hs]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  refine ⟨U,r,m,hU.trans hA,hsize,hT,?_,?_⟩
  · rw [hs]; exact (product_step p t hij hi hj hp).trans hk
  intro b
  rw [hs]
  apply le_trans _ (hdom b)
  calc
    _ ≤ prob a b^k*(prob c b*col p t A b) :=
      mul_le_mul_of_nonneg_left (hc' b) (pow_nonneg (prob_nonneg a b) _)
    _ = prob a b^k*prob c b*col p t A b := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu b) (col_nn _ _ _ _)
termination_by S.card
decreasing_by omega

theorem reduce (hn : 2≤n) (f : Profile n) (hf : ∀ i, Measurable (f i)) :
    ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
      Admissible t ∧ n=S.card+2*k ∧ terminal p t S ∧
      probAllHeads f≤(r:ℝ)^k*col p t S true ∧
      probAllTails f≤(1-(r:ℝ))^k*col p t S false := by
  obtain ⟨p,t,ht,hH,hT⟩ := Pareto.dominate hn f hf
  obtain ⟨S,r,k,_,hc,hu,_,hh⟩ := peel p t Finset.univ 0 0 (by simp)
  refine ⟨p,t,S,r,k,ht,hc,hu,hH.trans ?_,hT.trans ?_⟩
  · have h := hh true
    rw [pow_zero,one_mul] at h
    exact h
  have h := hh false
  rw [pow_zero,one_mul] at h
  exact h

/-- A strict counterexample is equivalent to a remaining team on which
every pair fails the signed test, and a common bias for the detached pairs. -/
def Witness (n : ℕ) (c : ℝ) :=
  ∃ (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (r : I) (k : ℕ),
    Admissible t ∧ n=S.card+2*k ∧ terminal p t S ∧
    c<(r:ℝ)^k*col p t S true ∧ c<(1-(r:ℝ))^k*col p t S false

theorem counter_iff (hn : 2≤n) (c : ℝ) :
    Witness n c ↔ ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      c<min (probAllHeads f) (probAllTails f) := by
  constructor
  · rintro ⟨p,t,S,r,k,_,hc,_,hH,hT⟩
    obtain ⟨f,hf,h₁,h₂⟩ := realize p t r k hc
    exact ⟨f,hf,by rw [h₁,h₂];exact lt_min hH hT⟩
  rintro ⟨f,hf,hu⟩
  obtain ⟨p,t,S,r,k,ht,hc,h,hh,hl⟩ := reduce hn f hf
  exact ⟨p,t,S,r,k,ht,hc,h,((lt_min_iff.mp hu).1.trans_le hh),((lt_min_iff.mp hu).2.trans_le hl)⟩

theorem odd_iff {x : ℝ} (ho : Odd n) (hn : 5≤n) (hx : x∈Set.Ioo (0:ℝ) 1)
    (h : headScore ((n-3)/2) x (pairBias x)=tailScore ((n-3)/2) x (pairBias x)) :
    IsGreatest (groupPairsValues ((n-3)/2)) (value n) ↔
      ¬Witness n (headScore ((n-3)/2) x (pairBias x)) := by
  rw [remaining_iff ho hn hx h,counter_iff (by omega)]
  push Not
  rfl

theorem all_odd_iff :
    (∀ n : ℕ, Odd n → 5≤n → IsGreatest (groupPairsValues ((n-3)/2)) (value n)) ↔
      ∀ n : ℕ, Odd n → 5≤n → ∀ x∈Set.Ioo (0:ℝ) 1,
        headScore ((n-3)/2) x (pairBias x)=tailScore ((n-3)/2) x (pairBias x) →
        ¬Witness n (headScore ((n-3)/2) x (pairBias x)) := by
  constructor
  · intro H n ho hn x hx h
    exact (odd_iff ho hn hx h).mp (H n ho hn)
  intro H n ho hn
  obtain ⟨x,hx,h⟩ := balanced_root ((n-3)/2) (by omega)
  exact (odd_iff ho hn hx h).mpr (H n ho hn x hx h)

end
end OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
