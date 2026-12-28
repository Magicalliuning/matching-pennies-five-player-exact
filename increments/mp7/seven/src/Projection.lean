import Saturate
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {b : Bool} {x y : Roll} {i : Player}

def Appears (t : Tab) (p : Bias) (b : Bool) (i : Player) (x : Roll) :=
  ∃ z, Wins t p b z ∧ ∀ a : Axis, i ∈ a.val → z a=x a

lemma appears_out (h : Appears t p b i x) (ht : Admissible t) : person t b i x=1 := by
  obtain ⟨z,hz,he⟩ := h
  have hh : person t b i z=person t b i x := by
    unfold person output
    congr 2
    exact funext (fun a => he _ a.property)
  exact hh.symm.trans (hz.person_one ht i)

lemma observed_hit (ht : Admissible t) (hx : 0 < mass p x)
    (hu : person t b i x=1) : Compatible t p b i x := by
  intro y hy
  by_contra! hn
  have hforce (a : Axis) (ha : i ∈ a.val) (he : x a=b) : y a=b := by
    by_contra hh
    have hl := difference hx hy.1 (d:=a) (fun e => hh (e.symm.trans he))
    have hg := hn a (Finset.mem_filter.mpr ⟨hl,ha⟩) he
    cases b <;> cases h0 : y a <;> simp [h0] at hh hg
  have hv : person t b i x ≤ person t b i y := by
    cases b
    · apply sub_le_sub_left
      apply ht.1 i
      intro a
      change y a.val ≤ x a.val
      cases he : x a.val
      · rw [hforce _ a.property he]
      · exact Bool.le_true _
    · apply ht.1 i
      intro a
      change x a.val ≤ y a.val
      cases he : x a.val
      · exact Bool.false_le _
      · rw [hforce _ a.property he]
  have hh := hy.person_one ht i
  rw [person_flip] at hh
  linarith only [hv,hh,hu]

theorem visible_iff (h : Least p t (value 7) w) (hx : 0 < mass p x) :
    Appears t p b i x ↔ person t b i x=1 ∧ ∀ a ∈ ports p i, Forces t p a b → x a=b := by
  constructor
  · intro hs
    refine ⟨appears_out hs h.admissible,?_⟩
    obtain ⟨z,hz,he⟩ := hs
    intro a ha h0
    rw [←he a (Finset.mem_filter.mp ha).2]
    exact h0 _ hz
  · rintro ⟨hu,hf⟩
    refine ⟨_,expand_row h hx (observed_hit h.admissible hx hu) hf,?_⟩
    intro a ha
    simp [raised,ha]

def flatRoll (p : Bias) (b : Bool) (d : Axis) (x : Roll) : Roll :=
  fun a => if a=d then !b else if a ∈ live p then b else x a

lemma flat_support (hx : 0 < mass p x) (b : Bool) (hd : d ∈ live p) :
    0 < mass p (flatRoll p b d x) := by
  apply support.mpr
  intro a
  by_cases ha : a=d
  · subst a;rw [flatRoll,if_pos rfl];exact (prob_live hd _).1
  by_cases hl : a∈live p
  · rw [flatRoll,if_neg ha,if_pos hl];exact (prob_live hl _).1
  · rw [flatRoll,if_neg ha,if_neg hl];exact support.mp hx a

theorem forced_endpoint (h : Least p t (value 7) w) (hd : d ∈ live p)
    (hf : Forces t p d b) :
    ∃ i ∈ d.val, ∀ a ∈ ports p i, a ≠ d → ¬Forces t p a (!b) := by
  by_contra! hn
  obtain ⟨x,hx⟩ := h.winning b
  have hh : Wins t p b (flatRoll p b d x) := by
    apply maximal h (flat_support hx.1 b hd)
    intro i y hy
    by_cases hi : i ∈ d.val
    · obtain ⟨a,ha,he,hu⟩ := hn i hi
      exact ⟨a,ha,by simp [flatRoll,he,(Finset.mem_filter.mp ha).1],hu y hy⟩
    · obtain ⟨a,ha,_,hy'⟩ := hit_colour h i hx hy
      have hne : a≠d := fun he => hi (he ▸ (Finset.mem_filter.mp ha).2)
      exact ⟨a,ha,by simp [flatRoll,hne,(Finset.mem_filter.mp ha).1],hy'⟩
  have he := hf _ hh
  rw [flatRoll,if_pos rfl] at he
  cases b <;> contradiction

theorem mixed_free (h : Least p t (value 7) w) (hd : d ∈ live p)
    (hm : ∀ i ∈ d.val, Mixed p t i ∧ Internal p i) : Free p t d := by
  refine ⟨hd,fun b hb => ?_⟩
  obtain ⟨i,hi,he⟩ := forced_endpoint h hd hb
  obtain ⟨a,ha,hf⟩ := (hm i hi).1 (!b)
  have hne : a=d := by
    by_contra hn
    exact he a ha hn hf
  subst a
  have h0 : Decodes t p d := by
    intro c
    cases b <;> cases c
    · exact hb
    · exact hf
    · exact hf
    · exact hb
  have hu (e : Axis) (hu : e ∈ ports p i) : e=d := by
    by_contra hn
    exact Finset.disjoint_left.mp ((h0.isolated h).2 e (Finset.mem_filter.mp hu).1
      (Ne.symm hn)) hi (Finset.mem_filter.mp hu).2
  obtain ⟨e,hl,he'⟩ := Finset.exists_mem_ne (hm i hi).2 d
  exact he' (hu e hl)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
