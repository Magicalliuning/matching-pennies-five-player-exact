import ForkSum
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section

namespace Fork
def inv (F : Rule) : Rule := fun x y => !(F (!x) (!y))
def left : Rule := fun x _ => x
def right : Rule := fun _ y => y
def full : Rule := fun _ _ => true
def empty : Rule := fun _ _ => false

lemma menu {F : Rule} (h : ordered F) :
    F=full ∨ F=empty ∨ F=left ∨ F=right ∨ F=both ∨ F=Small.either := by
  cases he : F false false
  · cases he' : F true true
    · right;left
      funext x y
      exact le_antisymm ((h x y true true (Bool.le_true _) (Bool.le_true _)).trans_eq he')
        (Bool.false_le _)
    cases hi : F false true <;> cases hj : F true false
    · right;right;right;right;left
      funext i j;cases i <;> cases j <;> simp [both,he,he',hi,hj]
    · right;right;left
      funext i j;cases i <;> cases j <;> simp [left,he,he',hi,hj]
    · right;right;right;left
      funext i j;cases i <;> cases j <;> simp [right,he,he',hi,hj]
    · right;right;right;right;right
      funext i j;cases i <;> cases j <;> simp [Small.either,he,he',hi,hj]
  · left;funext i j
    change F i j=true
    exact le_antisymm (Bool.le_true _) (he ▸ h false false i j (Bool.false_le _) (Bool.false_le _))

def gate (k : Signal) (F : Rule) (C : Bool → ℝ) (x : Bool) :=
  bern k.p (fun y => flag (F x y)*C y)

def tree (s k : Signal) (F : Rule) :=
  k.m*s.form (gate k F flag) + k.a*s.form (gate k F (constLine 1))

variable (s k : Signal)
lemma full_tree : tree s k full = s.U*k.U := by
  simp [tree,Signal.form,gate,bern,Signal.U,full,flag,constLine]
  ring

lemma empty_tree : tree s k empty = 0 := by
  simp [tree,Signal.form,gate,bern,empty,flag,constLine]

lemma left_tree : tree s k left = s.same*k.U := by
  simp [tree,Signal.form,gate,bern,Signal.U,left,flag,constLine,Signal.same]
  rw [show s.c=1-s.a-s.m by linarith only [s.sum]]
  ring

lemma right_tree : tree s k right = s.U*k.same := by
  simp [tree,Signal.form,gate,bern,Signal.U,right,flag,constLine,Signal.same]
  rw [show k.c=1-k.a-k.m by linarith only [k.sum]]
  ring

lemma both_tree : tree s k both = s.same*k.same := by
  simp [tree,Signal.form,gate,bern,both,flag,constLine,Signal.same]
  rw [show s.c=1-s.a-s.m by linarith only [s.sum],
    show k.c=1-k.a-k.m by linarith only [k.sum]]
  ring

lemma either_tree : tree s.rev k.rev Small.either =
    s.rev.U*k.rev.U-s.c*k.c*(s.p*k.p)*(2-s.p*k.p) := by
  simp [tree,Signal.form,gate,bern,Small.either,flag,constLine,Signal.U,Signal.rev]
  ring

theorem tree_bound (hs : s.Active) (hk : k.Active) {F : Rule} (h : ordered F) :
    s.bill k (tree s k F) (tree s.rev k.rev (inv F)) ≤ 31/40 := by
  rcases menu h with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show inv full=empty by rfl,full_tree,empty_tree]
    exact s.bill_one k hs hk
  · rw [show inv empty=full by rfl,empty_tree,full_tree,←s.bill_swap]
    exact s.rev.bill_one k.rev (s.active_rev hs) (k.active_rev hk)
  · rw [show inv left=left by funext x y;simp [inv,left],left_tree,left_tree]
    exact s.bill_copy k hs hk
  · rw [show inv right=right by funext x y;simp [inv,right],right_tree,right_tree,
      ←s.bill_comm k,mul_comm s.U,mul_comm s.rev.U]
    exact k.bill_copy s hk hs
  · rw [show inv both=Small.either by funext x y;cases x <;> cases y <;> rfl,both_tree,either_tree]
    exact s.bill_both k hs hk
  · rw [show inv Small.either=both by funext x y;cases x <;> cases y <;> rfl,both_tree,
      ←s.bill_swap]
    have he := either_tree s.rev k.rev
    rw [s.invol,k.invol] at he
    rw [he]
    have hu := s.rev.bill_both k.rev (s.active_rev hs) (k.active_rev hk)
    rwa [s.invol,k.invol] at hu

lemma tree_nn (F : Rule) : 0 ≤ tree s k F := by
  have h0 := s.hm
  have h1 := s.ha
  have h2 := k.hm
  have h3 := k.ha
  unfold tree Signal.form
  positivity

end Fork
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
