import MaskCatalogue

/-! A state stores two supports and the inputs still in use. We may
exchange the two colours while permuting and complementing the bits.
Every comparison below transports the actual biases. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient
open BinaryReduction (I Table)
open Profile (twist turn rev twist_avg)
open SignedPair (col)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure State (ι : Type) where
  active : Finset ι
  wins : Bool → Roll ι → Bool
  reads : ∀ b x y, (∀ i∈active,x i=y i) → wins b x=wins b y

def score (A : State ι) (b : Bool) := ind ∘ A.wins b

def Admits (A : State ι) (n : ℕ) :=
  ∀ p : Bias ι, ∃ (q : Bias (Die n)) (t : Table n), ∀ b,
    avg p (score A b) ≤ col q t Finset.univ b

def Refines (σ : Equiv.Perm ι) (c : Bool) (A B : State ι) :=
  (∀ i∈B.active,σ i∈A.active) ∧
    ∀ b x, A.wins b x=true → B.wins (turn c b) (twist σ c x)=true

def Same (σ : Equiv.Perm ι) (c : Bool) (A B : State ι) :=
  (∀ i,i∈B.active ↔ σ i∈A.active) ∧
    ∀ b x, A.wins b x=B.wins (turn c b) (twist σ c x)

variable {σ : Equiv.Perm ι} {c : Bool} {A B : State ι} {n : ℕ}

def transportBias (σ : Equiv.Perm ι) (c : Bool) (p : Bias ι) :=
  fun i => rev c (p (σ i))

def changeTable (c : Bool) (t : Table n) : Table n := fun i z => rev c (t i z)

lemma turn_twice (c b : Bool) : turn c (turn c b)=b := by cases c <;> cases b <;> rfl

lemma change_col (q : Bias (Die n)) (t : Table n) (c b : Bool) :
    col q (changeTable c t) Finset.univ b = col q t Finset.univ (turn c b) := by
  unfold col SignedPair.unanimous
  apply congrArg (BinaryReduction.Rigidity.avg q)
  funext z
  apply Finset.prod_congr rfl
  intro i _
  cases c <;> cases b <;> simp [changeTable,rev,turn,Box.orient,BinaryReduction.face]

lemma comparison (h : Refines σ c A B) (p : Bias ι) (b : Bool) :
    avg p (score A b) ≤ avg (transportBias σ c p) (score B (turn c b)) := by
  unfold transportBias
  rw [←twist_avg]
  apply avg_mono
  intro x
  apply Masks.ind_mono
  cases ha : A.wins b x
  · exact Bool.false_le _
  exact (h.2 b x ha).ge

theorem transfer (h : Refines σ c A B) (hb : Admits B n) : Admits A n := by
  intro p
  obtain ⟨q,t,hh⟩ := hb (transportBias σ c p)
  refine ⟨q,changeTable c t,fun b => ?_⟩
  rw [change_col]
  exact (comparison h p b).trans (hh _)

theorem tree (h : Ordered.Tree n Finset.univ (score A true) (score A false)) :
    Admits A n := by
  intro p
  obtain ⟨q,t,h1,h2⟩ := Ordered.run h p
  refine ⟨q,t,?_⟩
  intro b
  cases b
  · exact h2
  exact h1

omit [Fintype ι] [DecidableEq ι] in
lemma first (h : Same σ c A B) : Refines σ c A B :=
  ⟨fun i => (h.1 i).mp,fun b x h0 => (h.2 b x).symm.trans h0⟩

omit [Fintype ι] [DecidableEq ι] in
lemma back (h : Same σ c A B) : Same σ.symm c B A := by
  refine ⟨fun i => ?_,fun b x => ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (h.1 (σ.symm i)).symm
  have he : twist σ c (twist σ.symm c x)=x := by
    funext i
    simp [twist,turn_twice]
  rw [h.2,he,turn_twice]

theorem iff_same (h : Same σ c A B) : Admits A n ↔ Admits B n :=
  ⟨transfer (first (back h)),transfer (first h)⟩

def feasible (A : State ι) (e : ι → Die n) :=
  ∀ x y, A.wins true x=true → A.wins false y=true →
    ∀ i : Fin n, ∃ j∈A.active, i∈(e j).val ∧ x j≠y j

omit [Fintype ι] [DecidableEq ι] in
theorem wire (h : Refines σ c A B) {e : ι → Die n} (he : feasible B e) :
    feasible A (e ∘ σ.symm) := by
  intro x y hx hy i
  have hl := h.2 true x hx
  have hr := h.2 false y hy
  obtain ⟨j,hj,ha,hb⟩ : ∃ j∈B.active, i∈(e j).val ∧
      twist σ c x j≠twist σ c y j := by
    cases c
    · exact he _ _ hl hr i
    obtain ⟨j,hj,hi,hn⟩ := he _ _ hr hl i
    exact ⟨j,hj,hi,Ne.symm hn⟩
  refine ⟨σ j,h.1 j hj,by simpa using ha,?_⟩
  intro heq
  exact hb (congrArg (turn c) heq)

omit [Fintype ι] [DecidableEq ι] in
theorem wire_iff (h : Same σ c A B) (e : ι → Die n) :
    feasible A (e ∘ σ.symm) ↔ feasible B e := by
  refine ⟨?_,wire (first h)⟩
  intro ha
  have h0 := wire (first (back h)) ha
  rwa [show (e ∘ σ.symm) ∘ σ.symm.symm = e by funext j; simp] at h0

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient
