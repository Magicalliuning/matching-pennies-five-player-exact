import PoolTrial
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b c : Bool} {i : Player}
  {X Y : Kernel}

structure OpenTip (p : Bias) (r : Triangle) : Prop where
  step : Tip p r.k r.i r.j
  ld : r.d ∈ live p
  lf : r.f ∈ live p
  gap : r.e ∉ live p

def gentle (b : Bool) (f : Kernel) :=
  (∀ x, f x=0 ∨ f x=1) ∧ ∀ x y, Towards b x y → f x ≤ f y

structure Canon (r : Triangle) (b : Bool) (t : Tab) (X Y : Kernel) : Prop where
  left : Uses (extAt r.team r.i) X
  right : Uses (extAt r.team r.j) Y
  gx : gentle b X
  gy : gentle b Y
  rows : ∀ z,
    person t b r.i z=lamp r.d b z*X z ∧
    person t b r.j z=lamp r.f b z*Y z ∧
    person t b r.k z=lamp r.d b z*lamp r.f b z

def fix (r : Triangle) (b c : Bool) : Roll := fun e => if e=r.e then c else b
def plug (r : Triangle) (t : Tab) (b c : Bool) : Tab :=
  fun i x => t i (fun d => if d.val ∈ internal r.team then fix r b c d.val else x d)
def leaf (r : Triangle) (t : Tab) (b c : Bool) (i : Player) : Kernel :=
  fun z => person t b i (patch (internal r.team) z (fix r b c))
def clean (r : Triangle) (t : Tab) (b c : Bool) : Tab :=
  fun i x => if i=r.k then requireAll {r.d,r.f} b i x else
    if i∈r.team then gatePair b (requireAll {r.d,r.f} b i x) (plug r t b c i x) else t i x

lemma plug_ok (r : Triangle) (ht : Admissible t) (b c : Bool) :
    Admissible (plug r t b c) := by
  constructor
  · intro i x y he
    apply ht.1
    intro d
    by_cases h : d.val ∈ internal r.team <;> simp only [h,↓reduceIte]
    · exact le_rfl
    · exact he d
  · exact fun i _ => ht.2 i _

lemma clean_ok (r : Triangle) (ht : Admissible t) (b c : Bool) :
    Admissible (clean r t b c) := by
  have hp := plug_ok r ht b c
  have hr : Admissible (requireAll {r.d,r.f} b) := coded_adm _ _
  constructor
  · intro i x y he
    unfold clean
    split
    · exact hr.1 i he
    split
    · exact gatePair_mono b (hr.1 i he) (hp.1 i he)
    · exact ht.1 i he
  · intro i x
    unfold clean
    split
    · exact hr.2 i x
    split
    · exact gatePair_pure b (hr.2 i x) (hp.2 i x)
    · exact ht.2 i x

lemma leaf_gentle (r : Triangle) (ht : Admissible t) (b c : Bool) (i : Player) :
    gentle b (leaf r t b c i) := by
  constructor
  · intro x
    let z := patch (internal r.team) x (fix r b c)
    change face b (output t i z)=0 ∨ face b (output t i z)=1
    have hv : output t i z=0 ∨ output t i z=1 := ht.2 _ _
    rcases hv with h|h <;> cases b <;> simp [face,h]
  · intro x y hh
    apply Towards.on_row _ ht
    intro d hd
    by_cases he : d ∈ internal r.team
    · simpa only [patch,if_pos he] using hd
    simp only [patch,if_neg he] at hd ⊢
    exact hh _ hd

lemma normal (r : Triangle) (ht : Admissible t) (b c : Bool) :
    Canon r b (clean r t b c) (leaf r t b c r.i) (leaf r t b c r.j) := by
  refine ⟨?_,?_,leaf_gentle r ht _ _ _,leaf_gentle r ht _ _ _,?_⟩
  · intro x y h
    unfold leaf person
    rw [output_ext h]
  · intro x y h
    unfold leaf person
    rw [output_ext h]
  intro z
  have hi : person (requireAll {r.d,r.f} b) b r.i z=lamp r.d b z := by
    rw [on_mask]
    have h : ({r.d,r.f}:Batch).filter (fun a => r.i∈a.val)={r.d} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases he : a=r.d
      · rw [he];simp [r.edges.1]
      by_cases he' : a=r.f
      · rw [he'];simp [r.edges.2.2,r.ij,r.ki.symm,r.distinct.2.2]
      simp [he,he']
    rw [h];simp [stamp]
  have hj : person (requireAll {r.d,r.f} b) b r.j z=lamp r.f b z := by
    rw [on_mask]
    have h : ({r.d,r.f}:Batch).filter (fun a => r.j∈a.val)={r.f} := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      by_cases he : a=r.f
      · rw [he];simp [r.edges.2.2]
      by_cases he' : a=r.d
      · rw [he'];simp [r.edges.1,r.jk,r.ij.symm,r.distinct.2.2.symm]
      simp [he,he']
    rw [h];simp [stamp]
  have hk : person (requireAll {r.d,r.f} b) b r.k z=lamp r.d b z*lamp r.f b z := by
    rw [on_mask,Finset.filter_true_of_mem (by
      intro a ha
      rcases Finset.mem_insert.mp ha with h|h
      · rw [h,r.edges.1];simp
      · rw [Finset.mem_singleton.mp h,r.edges.2.2];simp)]
    simp [stamp,r.distinct.2.2.symm]
  have hr : Admissible (requireAll {r.d,r.f} b) := coded_adm _ _
  have hl (i : Player) (h1 : i≠r.k) (h2 : i∈r.team) :
      person (clean r t b c) b i z = person (requireAll {r.d,r.f} b) b i z *
        leaf r t b c i z := by
    simp only [person,output,clean,if_neg h1,if_pos h2]
    exact gatePair_face b (hr.2 _ _) ((plug_ok r ht b c).2 _ _)
  rw [hl r.i r.ki.symm (by simp [Triangle.team]),hl r.j r.jk (by simp [Triangle.team]),hi,hj]
  exact ⟨rfl,rfl,by simpa only [person,output,clean,↓reduceIte] using hk⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
