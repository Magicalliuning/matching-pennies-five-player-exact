import CoreFirst

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
abbrev Entry := Bool → Bool → I
def event (F G H : Entry) (s x y z : Bool) :=
  face s (F x y) * face s (G y z) * face s (H z x)
def column (a b c : ℝ) (F G H : Entry) (s : Bool) := law3 a b c (event F G H s)

abbrev Token := Die 3
def D : Token := ⟨{2,0},by decide⟩
def E : Token := ⟨{0,1},by decide⟩
def J : Token := ⟨{1,2},by decide⟩

lemma different : D≠E ∧ E≠J ∧ J≠D := by decide
lemma all_three : (Finset.univ : Finset Token)={D,E,J} := by decide
lemma all_tokens (x : Token) : x=D ∨ x=E ∨ x=J := by
  have hx := Finset.mem_univ x
  rwa [all_three,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx

def assign {α : Type} (x y z : α) (d : Token) := if d=D then x else if d=E then y else z

lemma vals {α : Type} (x y z : α) :
    assign x y z D=x ∧ assign x y z E=y ∧ assign x y z J=z := by
  simp [assign,different.1.symm,different.2.2,different.2.1.symm]

def cubeEquiv : (Bool × Bool × Bool) ≃ Outcome 3 where
  toFun a := assign a.1 a.2.1 a.2.2
  invFun v := (v D,v E,v J)
  left_inv a := by
    obtain ⟨x,y,z⟩ := a
    simp only [(vals x y z).1,(vals x y z).2.1,(vals x y z).2.2]
  right_inv v := by
    funext d
    rcases all_tokens d with rfl|rfl|rfl
    · exact (vals _ _ _).1
    · exact (vals _ _ _).2.1
    · exact (vals _ _ _).2.2

lemma atom (p : Token → I) (x y z : Bool) :
    mass p (assign x y z) = prob (p D) x * prob (p E) y * prob (p J) z := by
  rw [mass_at,all_three,Finset.prod_insert (by simp [different.1,different.2.2.symm]),
    Finset.prod_insert (by simp [different.2.1]),Finset.prod_singleton,
    (vals x y z).1,(vals x y z).2.1,(vals x y z).2.2,mul_assoc]

lemma avg3 (p : Token → I) (f : Outcome 3 → ℝ) :
    avg p f = law3 (p D) (p E) (p J) (fun x y z => f (assign x y z)) := by
  rw [avg,←Equiv.sum_comp cubeEquiv]
  simp only [Fintype.sum_prod_type,cubeEquiv,Equiv.coe_fn_mk,atom,Fintype.sum_bool,prob,
    Bool.false_eq_true,↓reduceIte,law3,bern]
  ring

def row0 (u : Table 3) (x y : Bool) := u 0 (fun d => assign x y false d.1)
def row1 (u : Table 3) (y z : Bool) := u 1 (fun d => assign false y z d.1)
def row2 (u : Table 3) (z x : Bool) := u 2 (fun d => assign x false z d.1)

lemma table_eval (u : Table 3) (x y z : Bool) :
    u 0 (fun d => assign x y z d.1)=row0 u x y ∧
    u 1 (fun d => assign x y z d.1)=row1 u y z ∧
    u 2 (fun d => assign x y z d.1)=row2 u z x := by
  refine ⟨?_,?_,?_⟩
  · unfold row0
    congr 1
    funext d
    rcases all_tokens d.1 with hd|hd|hd
    · rw [hd,(vals _ _ _).1,(vals _ _ _).1]
    · rw [hd,(vals _ _ _).2.1,(vals _ _ _).2.1]
    · exact False.elim ((by decide : (0:Fin 3) ∉ J.val) (hd ▸ d.property))
  · unfold row1
    congr 1
    funext d
    rcases all_tokens d.1 with hd|hd|hd
    · exact False.elim ((by decide : (1:Fin 3) ∉ D.val) (hd ▸ d.property))
    · rw [hd,(vals _ _ _).2.1,(vals _ _ _).2.1]
    · rw [hd,(vals _ _ _).2.2,(vals _ _ _).2.2]
  · unfold row2
    congr 1
    funext d
    rcases all_tokens d.1 with hd|hd|hd
    · rw [hd,(vals _ _ _).1,(vals _ _ _).1]
    · exact False.elim ((by decide : (2:Fin 3) ∉ E.val) (hd ▸ d.property))
    · rw [hd,(vals _ _ _).2.2,(vals _ _ _).2.2]

def evaluate (u : Table 3) (s : Bool) (z : Outcome 3) :=
  ∏ i, face s (u i (fun d => z d.1))

lemma table_law (p : Token → I) (u : Table 3) (s : Bool) :
    avg p (evaluate u s) = column (p D) (p E) (p J) (row0 u) (row1 u) (row2 u) s := by
  have he (x y z : Bool) : evaluate u s (assign x y z) =
      event (row0 u) (row1 u) (row2 u) s x y z := by
    unfold evaluate event
    rw [show (Finset.univ : Finset (Fin 3))={0,1,2} by decide,
      Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton,
      (table_eval u x y z).1,(table_eval u x y z).2.1,(table_eval u x y z).2.2,mul_assoc]
  rw [avg3]
  simp only [he,column]

def make (F G H : Entry) : Table 3
  | 0 => fun x => F (x ⟨D,by decide⟩) (x ⟨E,by decide⟩)
  | 1 => fun x => G (x ⟨E,by decide⟩) (x ⟨J,by decide⟩)
  | 2 => fun x => H (x ⟨J,by decide⟩) (x ⟨D,by decide⟩)

lemma made (a b c : I) (F G H : Entry) (s : Bool) :
    avg (assign a b c) (evaluate (make F G H) s) = column a b c F G H s := by
  rw [table_law,(vals _ _ _).1,(vals _ _ _).2.1,(vals _ _ _).2.2]
  have h0 : row0 (make F G H)=F := by
    funext x y
    change F (assign x y false D) (assign x y false E)=_
    rw [(vals _ _ _).1,(vals _ _ _).2.1]
  have h1 : row1 (make F G H)=G := by
    funext x y
    change G (assign false x y E) (assign false x y J)=_
    rw [(vals _ _ _).2.1,(vals _ _ _).2.2]
  have h2 : row2 (make F G H)=H := by
    funext x y
    change H (assign y false x J) (assign y false x D)=_
    rw [(vals _ _ _).2.2,(vals _ _ _).1]
  rw [h0,h1,h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Small
