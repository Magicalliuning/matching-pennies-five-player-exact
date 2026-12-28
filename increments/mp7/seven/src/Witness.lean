import CoverThree

/-! A live edge is indispensable at each endpoint even when one
only asks that every positive-mass success be retained. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {i : Player} {d e : Axis}

def AloneAt (t : Tab) (p : Bias) (i : Player) (d : Axis) :=
  ∃ x y, Wins t p true x ∧ Wins t p false y ∧ Hits d x y ∧
    ∀ e ∈ live p, i ∈ e.val → e ≠ d → ¬ Hits e x y

def SilentAt (t : Tab) (i : Player) (d : Axis) :=
  ∀ z b, output t i z = output t i (Function.update z d b)

theorem Least.not_silent (h : Least p t (value 7) w) (hd : d ∈ live p)
    (hi : i ∈ d.val) : ¬ SilentAt t i d := by
  intro hu
  obtain ⟨j,hij,hpair⟩ := other_vertex hi
  have hj : j ∈ d.val := by rw [hpair];simp
  have he : Decodes t p d := by
    apply h.leaf (i:=j)
    intro e he hj'
    by_contra hne
    obtain ⟨z,_,_,_,_,k,hk,hke,h1⟩ := h.pivot hd he (Ne.symm hne) true
    rw [hpair] at hk
    have hki : k=i := by simpa [show k≠j from fun heq => hke (heq.symm ▸ hj')] using hk
    rw [hki] at h1
    exact h1 (hu z true)
  have his := (he.isolated h).2
  obtain ⟨x,hx⟩ := h.winning true
  obtain ⟨y,hy⟩ := h.winning false
  have hxy : output t i x = output t i y := by
    rw [hu x (y d)]
    unfold output
    congr 1
    funext a
    by_cases ha : a.val=d
    · simp [ha]
    rw [Function.update_of_ne ha]
    by_contra hn
    exact Finset.disjoint_left.mp (his _ (difference hx.1 hy.1 hn) (Ne.symm ha)) hi a.property
  rw [win_support h.admissible hx.2 i,win_support h.admissible hy.2 i] at hxy
  exact one_ne_zero (α:=I) hxy

def Predict (t : Tab) (p : Bias) (i : Player) (d : Axis) (u : SeenDie 7 i → Bool) :=
  ∃ x, Wins t p true x ∧ ∀ a : SeenDie 7 i, a.val ≠ d → x a.val ≤ u a

open Classical in
def without (t : Tab) (p : Bias) (i : Player) (d : Axis) : Tab :=
  fun j u => if h : j=i then
    if Predict t p i d (fun a => u ⟨a.val,show j ∈ a.val.val by rw [h];exact a.property⟩)
    then 1 else 0 else t j u

lemma without_here (t : Tab) (p : Bias) (i : Player) (d : Axis) (u : SeenDie 7 i → Bool)
    [Decidable (Predict t p i d u)] :
    without t p i d i u = if Predict t p i d u then 1 else 0 := by
  by_cases h : Predict t p i d u <;> simp [without,h]

lemma without_adm (p : Bias) (ht : Admissible t) (i : Player) (d : Axis) :
    Admissible (without t p i d) := by
  classical
  constructor
  · intro j x y hxy
    by_cases hj : j=i
    · subst j
      rw [without_here,without_here]
      by_cases hx : Predict t p i d x
      · obtain ⟨z,hz,he⟩ := hx
        have hu : Predict t p i d x := ⟨z,hz,he⟩
        have hv : Predict t p i d y :=
          ⟨z,hz,fun a ha => (he a ha).trans (hxy a)⟩
        rw [if_pos hu,if_pos hv]
      · rw [if_neg hx]
        split <;> simp
    · simpa only [without,dif_neg hj] using ht.1 j hxy
  · intro j x
    by_cases hj : j=i
    · subst j
      rw [without_here];split <;> simp
    · simpa only [without,dif_neg hj] using ht.2 j x

lemma without_silent (t : Tab) (p : Bias) (i : Player) (d : Axis) :
    SilentAt (without t p i d) i d := by
  classical
  intro z b
  unfold output
  rw [without_here,without_here]
  have he : Predict t p i d (fun a => z a.val) ↔
      Predict t p i d (fun a => Function.update z d b a.val) := by
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,fun a ha => by simpa only [Function.update_of_ne ha] using h a ha⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,fun a ha => by simpa only [Function.update_of_ne ha] using h a ha⟩
  simp only [he]

lemma Least.alone (h : Least p t (value 7) w) (hd : d ∈ live p)
    (hi : i ∈ d.val) : AloneAt t p i d := by
  classical
  by_contra hn
  let u := without t p i d
  have hv : ∀ b z, Wins t p b z → win u b z = 1 := by
    intro b z hz
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j=i
    · subst j
      unfold u output
      rw [without_here]
      cases b
      · have hbad : ¬ Predict t p i d (fun a => z a.val) := by
          rintro ⟨x,hx,he⟩
          have nohit (e : Axis) (_ : e ∈ live p) (hie : i ∈ e.val) (hne : e ≠ d) :
              ¬ Hits e x z := by
            rintro ⟨h1,h2⟩
            have hh : x e ≤ z e := he ⟨e,hie⟩ hne
            rw [h1,h2] at hh
            exact (by decide : ¬ true ≤ false) hh
          obtain ⟨e,he',hi',hx',hz'⟩ := hx.hit hz h.admissible i
          have hed : e=d := by
            by_contra ha
            exact nohit e he' hi' ha ⟨hx',hz'⟩
          exact hn ⟨x,z,hx,hz,hed ▸ (show Hits e x z from ⟨hx',hz'⟩),nohit⟩
        rw [if_neg hbad]
        simp [face]
      · have hp : Predict t p i d (fun a => z a.val) := ⟨z,hz,fun _ _ => le_rfl⟩
        rw [if_pos hp]
        simp [face]
    · have he : output u j z = output t j z := by simp [u,output,without,hj]
      rw [he,win_support h.admissible hz.2 j]
      cases b <;> simp [face]
  obtain ⟨v,hl⟩ := h.retain (without_adm p h.admissible i d) hv
  exact hl.not_silent hd hi (without_silent _ _ _ _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
