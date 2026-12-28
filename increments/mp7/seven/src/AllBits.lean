import Wing
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d : Axis} {b : Bool}

def usesAll (p : Bias) (b : Bool) (i : Player) (x : SeenDie 7 i → Bool) :=
  ∀ a ∈ ports p i, Extra.fillLocal i x a=b

open Classical in
def coded (p : Bias) (b : Bool) : Tab := fun i x =>
  if usesAll p b i x then (if b then 1 else 0) else (if b then 0 else 1)

lemma coded_read (p : Bias) (b : Bool) (i : Player) (z : Roll) :
    person (coded p b) b i z=stamp b (ports p i) z := by
  classical
  have he : usesAll p b i (fun d => z d.1) ↔ ∀ a ∈ ports p i, z a=b := by
    unfold usesAll
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    simp [Extra.fillLocal,(Finset.mem_filter.mp ha).2]
  by_cases hs : ∀ a ∈ ports p i, z a=b
  · have hu : stamp b (ports p i) z=1 :=
      Finset.prod_eq_one fun a ha => by simp [lamp,hs a ha]
    rw [hu]
    have hh := he.mpr hs
    cases b <;> simp [person,output,coded,hh,face]
  · have hh : ¬usesAll p b i (fun d => z d.1) := fun h0 => hs (he.mp h0)
    push Not at hs
    obtain ⟨a,ha,h⟩ := hs
    have hu : stamp b (ports p i) z=0 := Finset.prod_eq_zero ha (by simp [lamp,h])
    rw [hu]
    cases b <;> simp [person,output,coded,hh,face]

lemma person_flip (t : Tab) (i : Player) (b : Bool) (z : Roll) :
    person t (!b) i z = 1-person t b i z := by cases b <;> simp [person,face]

lemma coded_adm (p : Bias) (b : Bool) : Admissible (coded p b) := by
  classical
  constructor
  · intro i x y h
    have hx (a) (ha : a ∈ ports p i) : Extra.fillLocal i x a ≤ Extra.fillLocal i y a := by
      simp only [Extra.fillLocal,dif_pos (Finset.mem_filter.mp ha).2]
      exact h _
    unfold coded
    cases b
    · by_cases hy : usesAll p false i y
      · have hu : usesAll p false i x :=
          fun a ha => le_antisymm ((hx a ha).trans_eq (hy a ha)) (Bool.false_le _)
        rw [if_pos hu,if_pos hy]
      · rw [if_neg hy]
        by_cases hv : usesAll p false i x <;> simp [hv]
    · by_cases hu : usesAll p true i x
      · have hv : usesAll p true i y :=
          fun a ha => le_antisymm (Bool.le_true _) ((hu a ha).symm.trans_le (hx a ha))
        rw [if_pos hu,if_pos hv]
      · rw [if_neg hu]
        simp
  · intro i x
    unfold coded
    cases b <;> split <;> simp

lemma fails_at (h : Least p t (value 7) w) {z : Roll} (hz : Wins t p (!b) z)
    (i : Player) : ∃ a ∈ ports p i, z a ≠ b := by
  obtain ⟨x,hx⟩ := h.winning b
  cases b
  · obtain ⟨a,ha,hi,hz',_⟩ := Wins.hit (x:=z) hz hx h.admissible i
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,by simp [hz']⟩
  · obtain ⟨a,ha,hi,_,hz'⟩ := Wins.hit hx (y:=z) hz h.admissible i
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,by simp [hz']⟩

lemma Uniform.recode (hu : Uniform p t b) (h : Least p t (value 7) w) :
    ∃ v, Least p (coded p b) (value 7) v := by
  apply h.retain (coded_adm _ _)
  intro c z hz
  apply Finset.prod_eq_one
  intro i _
  change person (coded p b) c i z=1
  by_cases he : c=b
  · subst c
    rw [coded_read]
    exact Finset.prod_eq_one fun a ha => by
      simp [lamp,hu a (Finset.mem_filter.mp ha).1 z hz]
  · have he' : c=(!b) := by cases b <;> cases c <;> simp at he ⊢
    subst c
    obtain ⟨a,ha,hz'⟩ := fails_at h hz i
    have hg : stamp b (ports p i) z=0 := Finset.prod_eq_zero ha (by simp [lamp,hz'])
    rw [person_flip,coded_read,hg,sub_zero]

lemma coded_forced (p : Bias) (b : Bool) {a : Axis} (ha : a ∈ live p) :
    Forces (coded p b) p a b := by
  intro z hz
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<a.val.card by rw [a.property];decide)
  by_contra hne
  have hh := hz.person_one (coded_adm _ _) i
  rw [coded_read] at hh
  have hv : stamp b (ports p i) z=0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨ha,hi⟩) (by simp [lamp,hne])
  linarith only [hh,hv]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
