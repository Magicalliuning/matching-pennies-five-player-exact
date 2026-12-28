import FreeLocal

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {w : ℝ} {b : Bool} {x y z : Roll} {i : Player}

def Compatible (t : Tab) (p : Bias) (b : Bool) (i : Player) (z : Roll) :=
  ∀ y, Wins t p (!b) y → ∃ a ∈ ports p i, z a=b ∧ y a=(!b)

lemma no_extra (h : Least p t (value 7) w) (hu : Admissible u)
    (he : ∀ c z, Wins t p c z → win u c z=1)
    (hz : Wins u p b z) : Wins t p b z := by
  obtain ⟨v,hv⟩ := h.retain hu he
  have h1 : winMass t b p=winMass u b p := by
    cases b
    · exact h.balancedT.trans hv.balancedT.symm
    · exact h.balancedH.trans hv.balancedH.symm
  refine ⟨hz.1,?_⟩
  by_contra! hn
  have hh : winMass t b p < winMass u b p := by
    unfold winMass avg
    apply Finset.sum_lt_sum
    · intro x _
      rcases (mass_good p x).eq_or_lt with hm|hm
      · rw [←hm,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hm.le
      rcases le_or_gt (win t b x) 0 with hw|hw
      · exact hw.trans (Finset.prod_nonneg (fun _ _ => (face_range _ _).1))
      rw [he b x ⟨hm,hw⟩]
      exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
    · exact ⟨z,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn.trans_lt hz.2) hz.1⟩
  exact hh.ne h1

def accepts (p : Bias) (b : Bool) (z : Roll) (i : Player) (x : SeenDie 7 i → Bool) :=
  ∀ a ∈ ports p i, z a=b → Extra.fillLocal i x a=b

open Classical in
def addWin (t : Tab) (p : Bias) (b : Bool) (z : Roll) : Tab := fun i x =>
  if accepts p b z i x then (if b then 1 else 0) else t i x

lemma add_adm (ht : Admissible t) (p : Bias) (b : Bool) (z : Roll) :
    Admissible (addWin t p b z) := by
  classical
  constructor
  · intro i x y hxy
    have hu (a) (ha : a ∈ ports p i) : Extra.fillLocal i x a ≤ Extra.fillLocal i y a := by
      simp only [Extra.fillLocal,dif_pos (Finset.mem_filter.mp ha).2]
      exact hxy _
    cases b
    · by_cases hy : accepts p false z i y
      · have hx : accepts p false z i x :=
          fun a ha he => le_antisymm ((hu a ha).trans_eq (hy a ha he)) (Bool.false_le _)
        simp [addWin,hx,hy]
      · by_cases hx : accepts p false z i x
        · simp [addWin,hx,hy]
        · simpa only [addWin,if_neg hx,if_neg hy] using ht.1 i hxy
    · by_cases hx : accepts p true z i x
      · have hy : accepts p true z i y :=
          fun a ha he => le_antisymm (Bool.le_true _) ((hx a ha he).symm.trans_le (hu a ha))
        simp [addWin,hx,hy]
      · by_cases hy : accepts p true z i y
        · simp [addWin,hx,hy]
          exact (t i x).property.2
        · simpa only [addWin,if_neg hx,if_neg hy] using ht.1 i hxy
  · intro i x
    unfold addWin
    split
    · cases b <;> simp
    · exact ht.2 i x

lemma maximal (h : Least p t (value 7) w) (hz : 0 < mass p z)
    (hc : ∀ i, Compatible t p b i z) : Wins t p b z := by
  classical
  have he (i : Player) (x : Roll) (a : Axis) (ha : a ∈ ports p i) :
      Extra.fillLocal i (fun d => x d.val) a=x a := by
    simp [Extra.fillLocal,(Finset.mem_filter.mp ha).2]
  apply no_extra h (add_adm h.admissible p b z)
  · intro c y hy
    apply Finset.prod_eq_one
    intro i _
    by_cases hx : accepts p b z i (fun d => y d.val)
    · have hb : c=b := by
        by_contra hn
        have hh : c=(!b) := by cases c <;> cases b <;> simp at hn ⊢
        rw [hh] at hy
        obtain ⟨a,ha,hu,hv⟩ := hc i y hy
        have h0 := hx a ha hu
        rw [he i y a ha,hv] at h0
        cases b <;> contradiction
      subst c
      cases b <;> simp [output,addWin,hx,face]
    · have h1 : output (addWin t p b z) i y=output t i y := by simp [output,addWin,hx]
      rw [h1]
      exact hy.person_one h.admissible _
  · refine ⟨hz,?_⟩
    apply Finset.prod_pos
    intro i _
    have hx : accepts p b z i (fun d => z d.val) :=
      fun a ha h0 => (he _ _ a ha).trans h0
    cases b <;> simp [output,addWin,hx,face]

def raised (p : Bias) (b : Bool) (i : Player) (x : Roll) : Roll := fun a =>
  if a∈live p ∧ i ∉ a.val then b else x a

lemma raised_support (hx : 0 < mass p x) (b : Bool) (i : Player) :
    0 < mass p (raised p b i x) := by
  apply support.mpr
  intro a
  unfold raised
  split
  · next h => exact (prob_live h.1 _).1
  · exact support.mp hx a

theorem expand_row (h : Least p t (value 7) w) (hx : 0 < mass p x)
    (hc : Compatible t p b i x) (hf : ∀ a ∈ ports p i, Forces t p a b → x a=b) :
    Wins t p b (raised p b i x) := by
  apply maximal h (raised_support hx b i)
  intro j y hy
  by_cases hj : j=i
  · subst j
    obtain ⟨a,ha,hx',hy'⟩ := hc y hy
    have ha' := (Finset.mem_filter.mp ha).2
    exact ⟨a,ha,by simp [raised,ha',hx'],hy'⟩
  by_contra! hn
  have hold (a : Axis) (ha : a ∈ ports p j) (hy : y a=(!b)) : i ∈ a.val := by
    by_contra hi
    exact hn a ha (by simp [raised,(Finset.mem_filter.mp ha).1,hi]) hy
  obtain ⟨v,hv⟩ := h.winning b
  obtain ⟨a,ha,_,hy'⟩ := hit_colour h j hv hy
  have hi := hold a ha hy'
  have hag := spoke_only hj (Finset.mem_filter.mp ha).2 hi
  have hh : Forces t p a b := by
    intro u hu
    obtain ⟨d,hd,hu',hy''⟩ := hit_colour h j hu hy
    have he := spoke_only hj (Finset.mem_filter.mp hd).2 (hold d hd hy'')
    rwa [hag,←he]
  have hx' := hf a (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hi⟩) hh
  exact hn a ha (by simp [raised,hi,hx']) hy'

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
