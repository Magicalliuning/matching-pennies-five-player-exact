import Layout
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Idents (b : Bool) (L : Batch) (x : Roll) := ∀ a ∈ L, x a=b
def Meets (b : Bool) (L : Batch) (S : Team) (x : Roll) :=
  ∀ i ∈ S, ∃ a ∈ L, i ∈ a.val ∧ x a=b

def prior (L : Batch) : Bias := fun d =>
  if d∈L then ⟨1/2,by norm_num,by norm_num⟩ else 0

def requireAll (L : Batch) (b : Bool) : Tab := coded (prior L) b

variable {p : Bias} {t : Tab} {w : ℝ} {b c : Bool} {L P : Batch} {S : Team} {x : Roll}

lemma prior_live (L : Batch) : live (prior L)=L := by
  ext a
  by_cases ha : a∈L <;> norm_num [mem_live,prior,ha]

lemma on_mask (L : Batch) (b : Bool) (i : Player) (x : Roll) :
    person (requireAll L b) b i x = stamp b (L.filter (fun a => i ∈ a.val)) x := by
  rw [requireAll,coded_read,ports,prior_live]

lemma off_mask (L : Batch) (b : Bool) (i : Player) (x : Roll) :
    person (requireAll L b) (!b) i x = 1-stamp b (L.filter (fun a => i ∈ a.val)) x := by
  rw [person_flip,on_mask]

lemma mask_scope (L : Batch) (b c : Bool) (S : Team) : Uses L (raw (requireAll L b) c S) := by
  intro x y he
  apply Finset.prod_congr rfl
  intro i _
  change person (requireAll L b) c i x=person (requireAll L b) c i y
  have hh : stamp b (L.filter (fun a => i ∈ a.val)) x=stamp b (L.filter (fun a => i ∈ a.val)) y :=
    stamp_read _ _ x y (fun d hd => he d (Finset.mem_filter.mp hd).1)
  by_cases hc : c=b
  · rw [hc,on_mask,on_mask,hh]
  have hne : c=(!b) := by cases c <;> cases b <;> simp at hc ⊢
  rw [hne,off_mask,off_mask,hh]

lemma stamp_one (h : Idents b L x) : stamp b L x=1 :=
  Finset.prod_eq_one fun _ ha => by simp [lamp,h _ ha]
lemma stamp_zero (h : ¬ Idents b L x) : stamp b L x=0 := by
  unfold Idents at h
  push Not at h
  obtain ⟨a,ha,he⟩ := h
  exact Finset.prod_eq_zero ha (by simp [lamp,he])

lemma on_selected (h : Idents b P x)
    (hs : ∀ i ∈ S, ∀ a ∈ L, i ∈ a.val → a ∈ P) :
    raw (requireAll L b) b S x=1 := by
  apply Finset.prod_eq_one
  intro i hi
  change person _ _ _ _=1
  rw [on_mask]
  exact stamp_one fun d hd => h d (hs i hi d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)

lemma on_all (h : Idents b L x) : win (requireAll L b) b x=1 :=
  on_selected h (S:=Finset.univ) (fun _ _ _ h _ => h)

lemma off_selected (h : Meets (!b) L S x) :
    raw (requireAll L b) (!b) S x=1 := by
  apply Finset.prod_eq_one
  intro i hi
  change person _ _ _ _=1
  rw [off_mask,stamp_zero,sub_zero]
  obtain ⟨d,hd,hi',he⟩ := h i hi
  intro hall
  have h0 := hall d (Finset.mem_filter.mpr ⟨hd,hi'⟩)
  rw [he] at h0
  cases b <;> contradiction

lemma off_all (h : Meets (!b) L Finset.univ x) : win (requireAll L b) (!b) x=1 :=
  off_selected h

lemma off_selected' (h : Meets b L S x) :
    raw (requireAll L (!b)) b S x=1 := by
  have he := off_selected (b:= !b) (L:=L) (S:=S) (x:=x) (by rw [Bool.not_not];exact h)
  rwa [Bool.not_not] at he

lemma ident_le_raw (h : ∀ x, Idents b P x → raw t c S x=1) (p : Bias) :
    probSet p b P ≤ avg p (raw t c S) := by
  rw [←stamp_avg]
  apply avg_mono
  intro z
  by_cases hz : Idents b P z
  · rw [stamp_one hz,h z hz]
  · rw [stamp_zero hz];exact raw_nn _ _ _ _

lemma win_unit (t : Tab) (b : Bool) (x : Roll) : win t b x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)

lemma front_wins (p : Bias) (L : Batch) (b : Bool) :
    probSet p b L ≤ winMass (requireAll L b) b p :=
  ident_le_raw (t:=requireAll L b) (S:=Finset.univ) (fun _ he => on_all he) p

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
