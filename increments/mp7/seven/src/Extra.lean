import Global72
/-! A second independent bit on each of the 21 pairs.
This is a relaxation only in notation. Every pair of post-split
slices can be encoded with its original shared bit. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extra
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

abbrev Family := Roll → Tab
def Private (A : Family) :=
  ∀ d : Axis, ∀ x y : Roll, (∀ a ≠ d, x a=y a) → Outside d (A x) (A y)

def outcome (A : Family) (p q : Bias) (b : Bool) :=
  avg q (fun x => winMass (A x) b p)

variable {p q : Bias} {A B : Family} {d : Axis} {t u : Tab}

lemma update_pin (q : Bias) (d : Axis) (a : Bool) (f : Kernel) :
    avg q (fun z => f (Function.update z d a)) = avg (pin q d a) f := by
  have hh : Ignores (fun z => f (Function.update z d a)) d := by
    intro x y he
    apply congrArg f
    funext e
    by_cases h : e=d
    · simp [h]
    · simp [h,he _ h]
  rw [←pin_relabel q d a _ hh]
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good (pin q d a) z).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  · have he : Function.update z d a=z := by
      rw [←support_pin_eq h,Function.update_eq_self]
    simp only [he]

lemma clamp_win (t : Tab) (p : Bias) (d : Axis) (b c : Bool) :
    winMass (clamped t d c) b p = winMass t b (pin p d c) := by
  have hx := (clamped_blind t d c).fixed p c
  have hy := (clamped_agrees t d c).pin_scores p
  cases b
  · exact hx.2.symm.trans hy.2
  · exact hx.1.symm.trans hy.1

def freeze (A : Family) (d : Axis) (u : Bool × Bool) : Family :=
  fun z => clamped (A (Function.update z d u.1)) d u.2

lemma freeze_private (h : Private A) (d : Axis) (r : Bool × Bool) :
    Private (freeze A d r) := by
  intro e x y he
  have hv : ∀ u ≠ e, Function.update x d r.1 u=Function.update y d r.1 u := by
    intro u hu
    by_cases hh : u=d
    · simp [hh]
    · simp [hh,he u hu]
  intro i hi
  unfold freeze clamped
  funext z
  rw [h e _ _ hv i hi]

lemma freeze_qty (A : Family) (p q : Bias) (d : Axis) (a : Bool × Bool) (b : Bool) :
    outcome (freeze A d a) p (pin q d false) b =
      outcome A (pin p d a.2) (pin q d a.1) b := by
  have he : Ignores (fun x => winMass (freeze A d a x) b p) d := by
    intro x y hh
    have hx : Function.update x d a.1=Function.update y d a.1 := by
      funext k
      by_cases hk : k=d
      · simp [hk]
      · simp [hk,hh k hk]
    simp only [freeze,hx]
  unfold outcome
  rw [pin_relabel q d false _ he]
  simp only [freeze,clamp_win]
  exact update_pin q d a.1 (fun z => winMass (A z) b (pin p d a.2))

lemma freeze_outside (h : Private A) (d : Axis) (a b : Bool × Bool) (z : Roll) :
    Outside d (freeze A d a z) (freeze A d b z) := by
  have he : Outside d (A (Function.update z d a.1)) (A (Function.update z d b.1)) :=
    h d _ _ (fun u hu => by simp [hu])
  intro i hi
  have h1 := clamped_outside (d:=d)
    (t:=A (Function.update z d a.1)) (u:=A (Function.update z d a.1))
    (fun _ _ => rfl) a.2 i hi
  exact h1.symm.trans (clamped_outside he b.2 i hi)

def select (A : Family) (d : Axis) (a b : Bool × Bool) : Family :=
  fun z => switch (freeze A d b z) (freeze A d a z) d true

lemma select_private (h : Private A) (d : Axis) (a b : Bool × Bool) :
    Private (select A d a b) := by
  intro e x y he i hi
  unfold select switch
  funext u
  rw [freeze_private h d b e x y he i hi,freeze_private h d a e x y he i hi]

lemma switch_eq (ht : Blind t d) (hu : Blind u d) (he : Outside d t u) (p : Bias) (r : I)
    (b : Bool) :
    winMass (switch t u d true) b (Function.update p d r) =
      linear (winMass u b p) (winMass t b p) r := by
  have h1 : winMass (switch t u d true) b (pin p d true) = winMass u b p := by
    have hh := (switch_on he true).pin_scores p
    cases b
    · exact hh.2.trans (hu.fixed p true).2
    · exact hh.1.trans (hu.fixed p true).1
  have h0 : winMass (switch t u d true) b (pin p d false) = winMass t b p := by
    have hh := (switch_off t u d (by decide : false≠true)).pin_scores p
    cases b
    · exact hh.2.trans (ht.fixed p false).2
    · exact hh.1.trans (ht.fixed p false).1
  have hh (s) : pin (Function.update p d r) d s=pin p d s := by simp [pin]
  unfold winMass at h0 h1 ⊢
  unfold linear
  rw [avg_split _ d,hh,hh,h0,h1,Function.update_self,add_comm]

lemma select_qty (h : Private A) (p q : Bias) (d : Axis) (a b : Bool × Bool)
    (r : I) (c : Bool) :
    outcome (select A d a b) (Function.update p d r) (pin q d false) c =
      linear (outcome A (pin p d a.2) (pin q d a.1) c)
        (outcome A (pin p d b.2) (pin q d b.1) c) r := by
  rw [←freeze_qty A p q d a c,←freeze_qty A p q d b c]
  unfold outcome
  have he (z : Roll) : winMass (select A d a b z) c (Function.update p d r) =
      linear (winMass (freeze A d a z) c p) (winMass (freeze A d b z) c p) r :=
    switch_eq (clamped_blind _ _ _) (clamped_blind _ _ _) (freeze_outside h d b a z) _ _ _
  simp only [he,linear,avg_law]

lemma outcome_main (A : Family) (p q : Bias) (d : Axis) (b : Bool) :
    outcome A p q b =
      linear (outcome A (pin p d true) q b) (outcome A (pin p d false) q b) (p d) := by
  have h (z : Roll) : winMass (A z) b p =
      linear (winMass (A z) b (pin p d true)) (winMass (A z) b (pin p d false)) (p d) := by
    unfold winMass
    unfold linear
    rw [avg_split p d,add_comm]
  unfold outcome
  rw [funext h]
  exact avg_law _ _ _ _ _

lemma outcome_extra (A : Family) (p q : Bias) (d : Axis) (b : Bool) :
    outcome A p q b =
      linear (outcome A p (pin q d true) b) (outcome A p (pin q d false) b) (q d) := by
  unfold outcome
  unfold linear
  rw [avg_split q d,add_comm]

theorem ceiling (A : Family) (p q : Bias) (h : Private A) :
    min (outcome A p q true) (outcome A p q false) ≤ value 7 := by
  by_cases he : live q = ∅
  · obtain ⟨z,hz⟩ := pure_law he
    unfold outcome
    rw [hz,hz]
    exact (value_attained 7).2 ⟨(p,A z),rfl⟩
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let M := fun (u : Bool × Bool) c => outcome A (pin p d u.2) (pin q d u.1) c
  apply weighted_ceiling (fun u => M u true) (fun u => M u false)
  · intro a b r
    have hh := ceiling (select A d a b) (Function.update p d r) (pin q d false)
      (select_private h d a b)
    rw [select_qty h,select_qty h] at hh
    exact hh
  intro w _ c hc
  have hx (u : Bool) :
      linear (outcome A p (pin q d u) true) (outcome A p (pin q d u) false) w ≤ c := by
    rw [outcome_main A p _ d true,outcome_main A p _ d false,interchange_linear]
    exact ceiling_linear (hc (u,true)) (hc (u,false))
  rw [outcome_extra A p q d true,outcome_extra A p q d false,interchange_linear]
  exact ceiling_linear (hx true) (hx false)
termination_by (live q).card
decreasing_by exact pin_live hd _

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extra
