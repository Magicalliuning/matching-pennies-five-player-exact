import Pareto

/-! A signed test for removing two players. The two rows may randomize
privately, so disagreement is computed after conditional randomization. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}

def row (t : Table n) (i : Fin n) (z : Outcome n) : ℝ :=
  (t i fun d => z d.val : I)

def unanimous (t : Table n) (S : Finset (Fin n)) (b : Bool) (z : Outcome n) :=
  ∏ i ∈ S, face b (t i fun d => z d.val)

def col (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :=
  avg p (unanimous t S b)

def spin (x : ℝ) := 2*x-1
def disagree (x y : ℝ) := x*(1-y)+(1-x)*y

def drift (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * (spin (row t i z)+spin (row t j z)))

def mismatch (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool)
    (i j : Fin n) :=
  avg p (fun z => unanimous t S b z * disagree (row t i z) (row t j z))

lemma col_nn (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (b : Bool) :
    0≤col p t S b :=
  avg_nonneg (fun _ => Finset.prod_nonneg fun _ _ => (face_range _ _).1) p

lemma col_mono (p : Die n → I) (t : Table n) {A : Finset (Fin n)}
    (hu : A ⊆ S) (b : Bool) : col p t S b ≤ col p t A b := by
  unfold col unanimous avg
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (mass_good _ _)
  dsimp only
  rw [←Finset.prod_sdiff hu]
  exact mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => (face_range _ _).1))
    (Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2))

lemma pair_row (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) (z : Outcome n) :
    unanimous t (insert i (insert j S)) b z =
      face b (t i fun d => z d.val) * face b (t j fun d => z d.val) * unanimous t S b z := by
  rw [unanimous,Finset.prod_insert (by simp [hij,hi]),Finset.prod_insert hj,←mul_assoc]
  rfl

lemma identity (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (b : Bool) :
    4*col p t (insert i (insert j S)) b =
      2*col p t S b-2*mismatch p t S b i j+
        (if b then (1:ℝ) else -1)*drift p t S b i j := by
  unfold col drift mismatch avg
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [pair_row t hij hi hj]
  cases b <;> simp only [row,spin,disagree,face,Bool.false_eq_true,↓reduceIte] <;> ring

/-- S is the remaining team. No quotients are needed. -/
def passes (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  drift p t S true i j*col p t S false - drift p t S false i j*col p t S true ≤
    2*(mismatch p t S true i j*col p t S false + mismatch p t S false i j*col p t S true)

lemma ratio {H T U V : ℝ} (hh : H∈Set.Icc (0:ℝ) U) (ht : T∈Set.Icc (0:ℝ) V) :
    H*V+T*U≤U*V ↔ ∃ a : I, H≤(a:ℝ)*U ∧ T≤(1-(a:ℝ))*V := by
  constructor
  · intro h
    rcases (hh.1.trans hh.2).eq_or_lt with h0|h0
    · refine ⟨0,?_,?_⟩ <;> simp <;> linarith only [hh.2,h0,ht.2]
    let a : I := ⟨H/U,div_nonneg hh.1 h0.le,(div_le_one h0).mpr hh.2⟩
    have ha : (a:ℝ)*U=H := div_mul_cancel₀ _ h0.ne'
    refine ⟨a,ha.ge,?_⟩
    apply le_of_mul_le_mul_right _ h0
    linarith only [h,congrArg (fun x => x*V) ha]
  rintro ⟨a,h1,h2⟩
  linarith only [mul_le_mul_of_nonneg_right h1 (ht.1.trans ht.2),
    mul_le_mul_of_nonneg_right h2 (hh.1.trans hh.2)]

theorem passes_iff (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S) :
    passes p t S i j ↔ ∃ a : I, ∀ b : Bool,
      col p t (insert i (insert j S)) b ≤ prob a b*col p t S b := by
  have hu : S ⊆ insert i (insert j S) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have h (b : Bool) : col p t (insert i (insert j S)) b∈Set.Icc (0:ℝ) (col p t S b) :=
    ⟨col_nn _ _ _ _,col_mono p t hu b⟩
  have h1 := identity p t hij hi hj true
  have h2 := identity p t hij hi hj false
  simp only [Bool.false_eq_true,↓reduceIte] at h1 h2
  have h3 := congrArg (fun x => x*col p t S false) h1
  have h4 := congrArg (fun x => x*col p t S true) h2
  unfold passes
  rw [show (∃ a : I, ∀ b : Bool, col p t (insert i (insert j S)) b ≤ prob a b*col p t S b) ↔
    (∃ a : I, col p t (insert i (insert j S)) true≤(a:ℝ)*col p t S true ∧
      col p t (insert i (insert j S)) false≤(1-(a:ℝ))*col p t S false) from by
      exact exists_congr fun _ => ⟨fun h => ⟨h true,h false⟩,fun h b => by
        cases b;exact h.2;exact h.1⟩,←ratio (h true) (h false)]
  constructor <;> intro he <;> linarith only [he,h3,h4]

def product (p : Die n → I) (t : Table n) (S : Finset (Fin n)) :=
  2^S.card*(col p t S true*col p t S false)

theorem product_step (p : Die n → I) (t : Table n) (hij : i≠j) (hi : i∉S) (hj : j∉S)
    (hp : passes p t S i j) :
    product p t (insert i (insert j S)) ≤ product p t S := by
  obtain ⟨a,ha⟩ := (passes_iff p t hij hi hj).mp hp
  have hh := mul_le_mul (ha true) (ha false) (col_nn _ _ _ _)
    ((col_nn _ _ _ _).trans (ha true))
  change _≤(a:ℝ)*_ *((1-(a:ℝ))*_) at hh
  unfold product
  rw [Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj,
    pow_succ,pow_succ]
  have hu : 4*(col p t (insert i (insert j S)) true*col p t (insert i (insert j S)) false)
      ≤ col p t S true*col p t S false := by
    linarith only [hh,mul_nonneg (sq_nonneg (2*(a:ℝ)-1))
      (mul_nonneg (col_nn p t S true) (col_nn p t S false))]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0≤(2:ℝ)^S.card by positivity)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
