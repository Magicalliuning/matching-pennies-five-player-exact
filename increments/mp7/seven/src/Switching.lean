import TipChannel
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b c : Bool} {w : ℝ}

structure Live (p : Bias) (t : Tab) (r : Triangle) (b : Bool) : Prop where
  tip : Tip p r.k r.i r.j
  ld : r.d∈live p
  lf : r.f∈live p
  flex : Free p t r.e
  fd : Forces t p r.d b
  ff : Forces t p r.f b

def base (r : Triangle) (b : Bool) := requireAll {r.d,r.f} b
def decorate (r : Triangle) (t : Tab) (b : Bool) : Tab :=
  fun i x => if i=r.k then base r b i x else if i∈r.team then
      gatePair b (base r b i x) (t i x) else t i x

lemma decorate_ok (r : Triangle) (ht : Admissible t) (b : Bool) : Admissible (decorate r t b) := by
  have h0 : Admissible (base r b) := coded_adm _ _
  constructor
  · intro i x y he
    unfold decorate
    split
    · exact h0.1 i he
    split
    · exact gatePair_mono b (h0.1 i he) (ht.1 i he)
    exact ht.1 i he
  · intro i x
    unfold decorate
    split
    · exact h0.2 i _
    split
    · exact gatePair_pure b (h0.2 i _) (ht.2 i _)
    exact ht.2 i _

lemma decor (r : Triangle) (ht : Admissible t) (b : Bool) (z : Roll) :
    person (decorate r t b) b r.i z = lamp r.d b z * person t b r.i z ∧
    person (decorate r t b) b r.j z = lamp r.f b z * person t b r.j z ∧
    person (decorate r t b) b r.k z = lamp r.d b z * lamp r.f b z := by
  have hb : Admissible (base r b) := coded_adm _ _
  have hi : person (base r b) b r.i z=lamp r.d b z := by
    rw [base,on_mask]
    have he : ({r.d,r.f}:Batch).filter (fun a => r.i ∈ a.val)={r.d} := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases hd : d=r.d
      · rw [hd];simp [r.edges.1]
      by_cases hf : d=r.f
      · rw [hf];simp [r.edges.2.2,r.ij,r.ki.symm,r.distinct.2.2]
      simp [hd,hf]
    rw [he];simp [stamp]
  have hj : person (base r b) b r.j z=lamp r.f b z := by
    rw [base,on_mask]
    have he : ({r.d,r.f}:Batch).filter (fun a => r.j ∈ a.val)={r.f} := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases hf : d=r.f
      · rw [hf];simp [r.edges.2.2]
      by_cases hd : d=r.d
      · rw [hd];simp [r.edges.1,r.ij.symm,r.jk,r.distinct.2.2.symm]
      simp [hd,hf]
    rw [he];simp [stamp]
  have hr (i : Player) (h1 : i≠r.k) (h2 : i∈r.team) :
      person (decorate r t b) b i z = person (base r b) b i z * person t b i z := by
    simp only [person,output,decorate,if_neg h1,if_pos h2]
    exact gatePair_face b (hb.2 _ _) (ht.2 _ _)
  rw [hr r.i r.ki.symm (by simp [Triangle.team]),hr r.j r.jk (by simp [Triangle.team]),hi,hj]
  have hk := ((normal r ht b b).rows z).2.2
  exact ⟨rfl,rfl,by simpa only [person,output,base,decorate,clean,↓reduceIte] using hk⟩

lemma Live.keep (h : Live p t r b) (ht : Least p t (value 7) w) :
    ∀ c z, Wins t p c z → win (decorate r t b) c z=1 := by
  have he : CrossPair t p r.d r.f := by
    apply cross_of_local ht.admissible (i:=r.k)
    intro a ha hi
    have h0 := h.tip.sides ha hi
    rw [spoke_symm r.jk] at h0
    exact h0
  intro c z hz
  apply Finset.prod_eq_one
  intro i _
  change person (decorate r t b) c i z=1
  obtain ⟨h1,h2,h3⟩ := decor r ht.admissible b z
  by_cases hi : i ∈ r.team
  · simp only [Triangle.team,Finset.mem_insert,Finset.mem_singleton] at hi
    by_cases hc : c=b
    · subst c
      have hd := h.fd z hz
      have hf := h.ff z hz
      rcases hi with rfl|rfl|rfl <;> simp [h1,h2,h3,lamp,hd,hf,hz.person_one ht.admissible]
    have hx : c=(!b) := by cases c <;> cases b <;> simp at hc ⊢
    subst c
    have hu (i : Player) : person t b i z=0 := by
      have hv := hz.person_one ht.admissible i
      rw [person_flip] at hv;linarith
    rw [person_flip]
    rcases hi with rfl|rfl|rfl
    · rw [h1,hu,mul_zero,sub_zero]
    · rw [h2,hu,mul_zero,sub_zero]
    · rw [h3]
      rcases he.singles ht hz with hd|hd <;> cases b <;> simp [lamp,hd]
  have hn : i≠r.k := fun h0 => hi (by rw [h0];simp [Triangle.team])
  have hh : person (decorate r t b) c i z=person t c i z := by
    simp [person,output,decorate,hn,hi]
  exact hh.trans (hz.person_one ht.admissible i)

lemma clamp_person (t : Tab) (d : Axis) (c b : Bool) (i : Player) (z : Roll) :
    person (clamped t d c) b i z=person t b i (Function.update z d c) := by
  unfold person output clamped
  congr 2
  funext a
  by_cases hh : a.val=d <;> simp [hh]

def child (r : Triangle) (t : Tab) (b c : Bool) := clamped (decorate r t b) r.e c

lemma mode (r : Triangle) (ht : Admissible t) (b c : Bool) :
    Canon r b (child r t b c) (Solo.leaf r t b c r.i) (Solo.leaf r t b c r.j) := by
  have h0 := normal r ht b c
  refine ⟨h0.left,h0.right,h0.gx,h0.gy,?_⟩
  intro z
  let y := Function.update z r.e c
  have he : y r.e=c := Function.update_self _ _ _
  have hd : y r.d=z r.d := Function.update_of_ne r.distinct.1 _ _
  have hf : y r.f=z r.f := Function.update_of_ne r.distinct.2.1.symm _ _
  have hu (i : Player) : Solo.leaf r t b c i y=Solo.leaf r t b c i z := by
    unfold Solo.leaf person
    rw [output_ext (G:=r.team) (i:=i) (z:=y) (u:=z) (by
      intro d ha
      have hn : d≠r.e := fun h => (Finset.mem_filter.mp ha).2.2 (h.symm ▸ r.in_team.2.1)
      exact Function.update_of_ne hn _ _)]
  obtain ⟨h1,h2,h3⟩ := decor r ht b y
  simp only [child,clamp_person]
  change person (decorate r t b) b r.i y=_ ∧ person (decorate r t b) b r.j y=_ ∧
    person (decorate r t b) b r.k y=_
  rw [h1,h2,h3]
  refine ⟨?_,?_,by simp [lamp,hd,hf]⟩
  · by_cases ha : y r.d=b
    · rw [←left_read _ _ ha he,hu];simp only [lamp,hd]
    simp [lamp,←hd,ha]
  by_cases ha : y r.f=b
  · rw [←right_read _ _ ha he,hu];simp only [lamp,hf]
  simp [lamp,←hf,ha]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
