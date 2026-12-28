import TipAdj
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

/-! An auxiliary axis may supply its bit to the two members of any prescribed pair.
The assignment can repeat a pair. The main roll remains a single bit per original edge. -/
def Localized (A : Family) (d e : Axis) :=
  ∀ x y : Roll, (∀ a ≠ d, x a=y a) → Outside e (A x) (A y)
def Feasible (A : Family) := ∀ d : Axis, ∃ e, Localized A d e

variable {p q : Bias} {A : Family} {d e : Axis}

def freezeOn (A : Family) (d e : Axis) (u : Bool × Bool) : Family :=
  fun z => clamped (A (Function.update z d u.1)) e u.2

lemma freeze_local {i j : Axis} (h : Localized A i j) (d e : Axis) (u : Bool × Bool) :
    Localized (freezeOn A d e u) i j := by
  intro x y he
  have hv : ∀ a ≠ i, Function.update x d u.1 a = Function.update y d u.1 a := by
    intro a ha
    by_cases hh : a=d
    · simp [hh]
    · simp [hh,he a ha]
  intro k hk
  unfold freezeOn clamped
  funext z
  rw [h _ _ hv k hk]

lemma freeze_value (A : Family) (p q : Bias) (d e : Axis) (a : Bool × Bool) (b : Bool) :
    outcome (freezeOn A d e a) p (pin q d false) b =
      outcome A (pin p e a.2) (pin q d a.1) b := by
  have he : Ignores (fun x => winMass (freezeOn A d e a x) b p) d := by
    intro x y hh
    have hx : Function.update x d a.1=Function.update y d a.1 := by
      funext k
      by_cases hk : k=d
      · simp [hk]
      · simp [hk,hh k hk]
    simp only [freezeOn,hx]
  unfold outcome
  rw [pin_relabel q d false _ he]
  simp only [freezeOn,clamp_win]
  exact update_pin q d a.1 (fun z => winMass (A z) b (pin p e a.2))

lemma freeze_away (h : Localized A d e) (a b : Bool × Bool) (z : Roll) :
    Outside e (freezeOn A d e a z) (freezeOn A d e b z) := by
  have he : Outside e (A (Function.update z d a.1)) (A (Function.update z d b.1)) :=
    h _ _ (fun u hu => by simp [hu])
  intro i hi
  have h1 := clamped_outside (d:=e) (t:=A (Function.update z d a.1))
    (u:=A (Function.update z d a.1)) (fun _ _ => rfl) a.2 i hi
  exact h1.symm.trans (clamped_outside he b.2 i hi)

def fuse (A : Family) (d e : Axis) (a b : Bool × Bool) : Family :=
  fun z => switch (freezeOn A d e b z) (freezeOn A d e a z) e true

lemma fuse_ok (h : Feasible A) (d e : Axis) (a b : Bool × Bool) :
    Feasible (fuse A d e a b) := by
  intro i
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,?_⟩
  intro x y he k hk
  unfold fuse switch
  funext u
  rw [freeze_local hj d e b x y he k hk,freeze_local hj d e a x y he k hk]

lemma fuse_qty (h : Localized A d e) (p q : Bias) (a b : Bool × Bool) (r : I) (c : Bool) :
    outcome (fuse A d e a b) (Function.update p e r) (pin q d false) c =
      linear (outcome A (pin p e a.2) (pin q d a.1) c)
        (outcome A (pin p e b.2) (pin q d b.1) c) r := by
  rw [←freeze_value A p q d e a c,←freeze_value A p q d e b c]
  unfold outcome
  have he (z : Roll) : winMass (fuse A d e a b z) c (Function.update p e r) =
      linear (winMass (freezeOn A d e a z) c p) (winMass (freezeOn A d e b z) c p) r :=
    switch_eq (clamped_blind _ _ _) (clamped_blind _ _ _) (freeze_away h b a z) _ _ _
  simp only [he,linear,avg_law]

theorem ceiling (A : Family) (p q : Bias) (h : Feasible A) :
    min (outcome A p q true) (outcome A p q false) ≤ value 7 := by
  by_cases he : live q = ∅
  · obtain ⟨z,hz⟩ := pure_law he
    unfold outcome
    rw [hz,hz]
    exact (value_attained 7).2 ⟨(p,A z),rfl⟩
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨e,hs⟩ := h d
  let M := fun (u : Bool × Bool) c => outcome A (pin p e u.2) (pin q d u.1) c
  apply weighted_ceiling (fun u => M u true) (fun u => M u false)
  · intro a b r
    have hh := ceiling (fuse A d e a b) (Function.update p e r) (pin q d false)
      (fuse_ok h d e a b)
    rw [fuse_qty hs,fuse_qty hs] at hh
    exact hh
  intro w _ c hc
  have hx (u : Bool) :
      linear (outcome A p (pin q d u) true) (outcome A p (pin q d u) false) w ≤ c := by
    rw [outcome_main A p _ e true,outcome_main A p _ e false,interchange_linear]
    exact ceiling_linear (hc (u,true)) (hc (u,false))
  rw [outcome_extra A p q d true,outcome_extra A p q d false,interchange_linear]
  exact ceiling_linear (hx true) (hx false)
termination_by (live q).card
decreasing_by exact pin_live hd _

lemma copies_ok (h : Feasible A) (d : Axis) : Feasible (copies A d) := by
  intro i
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,?_⟩
  intro x y he k hk
  funext u
  unfold copies copyAt
  rw [hj x y he k hk]

theorem guard (h : Feasible A) (d : Axis) (p q : Bias) (b : Bool) :
    residual A d p q b * residual A d p q (!b) ≤
      value 7 * (residual A d p q b + residual A d p q (!b)) := by
  have hh (r : I) := ceiling (copies A d) (Function.update p d r) q (copies_ok h d)
  simp only [copy_identity] at hh
  have he := no_margin (residual_nn A d p q true) (residual_nn A d p q false) hh
  cases b
  · rw [mul_comm (residual _ _ _ _ _),add_comm];exact he
  · exact he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
