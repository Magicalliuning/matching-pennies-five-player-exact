import SignedPair

/-! Orientation diagnostics and a five-player monotone example.
The first diagnostic uses the four-bit example (a,a,b,b,c,c,d)
and its second-output flip from the protocol comparison. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.SignedPair.Example
open BinaryReduction BinaryReduction.Rigidity
noncomputable section

def bit (a : Bool) : ℝ := if a then 1 else 0

theorem orientation (a : Bool) :
    disagree (bit a) (bit a)=0 ∧ disagree (bit a) (bit (!a))=1 ∧
    spin (bit a)*spin (bit a)=1 ∧ spin (bit a)*spin (bit (!a))= -1 := by
  cases a <;> norm_num [bit,disagree,spin]

theorem fair11 :
    (bit true*bit true+bit false*bit false)/2=1/2 ∧
    (bit true*bit false+bit false*bit true)/2=0 := by norm_num [bit]

variable {n : ℕ}

lemma fix_bit (p : Die n → I) (d : Die n) (a : Bool) (f : Outcome n → ℝ) :
    avg (pin p d a) f=avg p (fun z => f (Function.update z d a)) := by
  have eq : avg (pin p d a) (fun z => f (Function.update z d a)) =
      avg p (fun z => f (Function.update z d a)) := by
    unfold avg
    rw [←finite_integral _ (fun z => f (Function.update z d a)),
      ←finite_integral _ (fun z => f (Function.update z d a))]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun z => congrArg f ?_
    funext e
    by_cases h : e=d
    · simp [h]
    simp [Function.update_of_ne h,bits,pin]
  rw [←eq]
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good (pin p d a) z).eq_or_lt with he|he
  · rw [←he,zero_mul,zero_mul]
  have hx : z d=a := by
    have hs := support.mp he d
    cases a <;> cases hz : z d <;> simp [pin,hz,prob] at hs ⊢
  dsimp only
  rw [show Function.update z d a=z by rw [←hx,Function.update_eq_self]]

def A : Die 5 := ⟨{0,2},by decide⟩
def B : Die 5 := ⟨{1,2},by decide⟩
def C : Die 5 := ⟨{2,3},by decide⟩
def D : Die 5 := ⟨{2,4},by decide⟩
def law (d : Die 5) : I :=
  if d=A ∨ d=B then ⟨1/2,by norm_num,by norm_num⟩
  else if d=C then ⟨9/10,by norm_num,by norm_num⟩
  else if d=D then ⟨1/10,by norm_num,by norm_num⟩ else 0

def hub (u v c d : Bool) := (c && d) || ((c || d) && u && v)
def vote (i : Fin 5) (u v c d : Bool) : Bool :=
  if i=0 then u else if i=1 then v else if i=2 then hub u v c d else if i=3 then c else d

def readAt (i : Fin 5) (x : SeenDie 5 i → Bool) (e : Die 5) :=
  if h : i∈e.val then x ⟨e,h⟩ else false

def table : Table 5 := fun i x =>
  if vote i (readAt i x A) (readAt i x B) (readAt i x C) (readAt i x D) then 1 else 0

lemma monotone : ∀ u v c d u' v' c' d' : Bool,
    u≤u' → v≤v' → c≤c' → d≤d' → hub u v c d≤hub u' v' c' d' := by decide

theorem legal : Admissible table := by
  constructor
  · intro i x y h
    have ht (e : Die 5) : readAt i x e ≤ readAt i y e := by
      unfold readAt;split
      · exact h _
      exact le_rfl
    have hi : vote i (readAt i x A) (readAt i x B) (readAt i x C) (readAt i x D) ≤
        vote i (readAt i y A) (readAt i y B) (readAt i y C) (readAt i y D) := by
      unfold vote
      split_ifs
      · exact ht A
      · exact ht B
      · exact monotone _ _ _ _ _ _ _ _ (ht A) (ht B) (ht C) (ht D)
      · exact ht C
      exact ht D
    unfold table
    split_ifs with hx hy
    · exact le_rfl
    · rw [hx] at hi
      exact (hy (top_le_iff.mp hi)).elim
    · exact zero_le_one
    exact le_rfl
  intro i x
  unfold table;split <;> simp

lemma read_vote (i : Fin 5) (z : Outcome 5) :
    table i (fun d => z d.val) = if vote i (z A) (z B) (z C) (z D) then 1 else 0 := by
  fin_cases i <;> simp (config := {decide := true}) [table,vote,readAt,A,B,C,D]

def blend (p : ℝ) (g : Bool → ℝ) := (1-p)*g false+p*g true

lemma split (p : Die 5 → I) (e : Die 5) (f : Outcome 5 → ℝ) :
    avg p f = blend (p e) (fun a => avg p (fun z => f (Function.update z e a))) := by
  rw [avg_split p e,fix_bit,fix_bit]
  rfl

def weight (f : Bool → Bool → Bool → Bool → ℝ) :=
  blend (1/2) (fun u => blend (1/2) (fun v =>
    blend (9/10) (fun c => blend (1/10) (fun d => f u v c d))))

lemma four (f : Bool → Bool → Bool → Bool → ℝ) :
    avg law (fun z => f (z A) (z B) (z C) (z D))=weight f := by
  have h1 : (law A:ℝ)=1/2 := by simp [law]
  have h2 : (law B:ℝ)=1/2 := by simp [law]
  have h3 : (law C:ℝ)=9/10 := by simp [law,show C≠A by decide,show C≠B by decide]
  have h4 : (law D:ℝ)=1/10 := by simp [law,show D≠A by decide,show D≠B by decide,show D≠C by decide]
  unfold weight
  rw [split law A,h1]
  apply congrArg (blend _)
  funext u
  simp only [Function.update_self,Function.update_of_ne (show B≠A by decide),
    Function.update_of_ne (show C≠A by decide),Function.update_of_ne (show D≠A by decide)]
  rw [split law B,h2]
  apply congrArg (blend _)
  funext v
  simp only [Function.update_self,Function.update_of_ne (show C≠B by decide),
    Function.update_of_ne (show D≠B by decide)]
  rw [split law C,h3]
  apply congrArg (blend _)
  funext c
  simp only [Function.update_self,Function.update_of_ne (show D≠C by decide)]
  rw [split law D,h4]
  apply congrArg (blend _)
  funext d
  simp only [Function.update_self,avg,←Finset.sum_mul]
  have h : ∑ z, mass law z=1 := by simpa [avg] using avg_one law
  rw [h,one_mul]

lemma column (S : Finset (Fin 5)) (b : Bool) :
    col law table S b=weight (fun u v c d =>
      ∏ i∈S, if vote i u v c d=b then (1:ℝ) else 0) := by
  rw [←four]
  apply congrArg (avg law)
  funext z
  apply Finset.prod_congr rfl
  intro i _
  rw [read_vote]
  cases b <;> cases h : vote i (z A) (z B) (z C) (z D) <;> norm_num [face]

def left : Finset (Fin 5) := {0,1,2}
def right : Finset (Fin 5) := {2,3,4}
def centre : Finset (Fin 5) := {2}

lemma full (b : Bool) : col law table Finset.univ b=9/400 := by
  rw [column,show (Finset.univ:Finset (Fin 5))={0,1,2,3,4} by decide]
  cases b <;> simp (config := {decide := true}) [weight,blend,vote,hub] <;> norm_num

lemma left_mass (b : Bool) : col law table left b=91/400 := by
  rw [column]
  cases b <;> simp (config := {decide := true}) [left,weight,blend,vote,hub] <;> norm_num

lemma right_mass (b : Bool) : col law table right b=36/400 := by
  rw [column]
  cases b <;> simp (config := {decide := true}) [right,weight,blend,vote,hub] <;> norm_num

lemma hub_mass : col law table centre true=118/400 ∧ col law table centre false=282/400 := by
  rw [column,column]
  simp (config := {decide := true}) [centre,weight,blend,vote,hub]; norm_num

theorem order_matters :
    passes law table right 0 1 ∧ passes law table left 3 4 ∧ ¬passes law table centre 0 1 := by
  rw [passes_iff _ _ (by decide : (0:Fin 5)≠1) (by decide : (0:Fin 5)∉right) (by decide),
      passes_iff _ _ (by decide : (3:Fin 5)≠4) (by decide : (3:Fin 5)∉left) (by decide),
      passes_iff _ _ (by decide : (0:Fin 5)≠1) (by decide : (0:Fin 5)∉centre) (by decide)]
  have h1 : insert 0 (insert 1 right)=Finset.univ := by decide
  have h2 : insert 3 (insert 4 left)=Finset.univ := by decide
  have h3 : insert 0 (insert 1 centre)=left := by decide
  rw [h1,h2,h3]
  refine ⟨⟨⟨1/2,by norm_num,by norm_num⟩,fun b => ?_⟩,
    ⟨⟨1/2,by norm_num,by norm_num⟩,fun b => ?_⟩,?_⟩
  · cases b <;> norm_num [full,right_mass,prob]
  · cases b <;> norm_num [full,left_mass,prob]
  rintro ⟨a,ha⟩
  have h := ha true
  have k := ha false
  rw [left_mass,hub_mass.1] at h
  rw [left_mass,hub_mass.2] at k
  simp only [prob,Bool.false_eq_true,↓reduceIte] at h k
  linarith only [h,k]

end
end OMA.S_matching_pennies_pairwise_shared_dice.SignedPair.Example
