import CellAverage

/-! Coarsen two binary inputs to a binary selector between two of
the four joint patterns. The other inputs keep their biases. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Cell
open BinaryReduction (I)
noncomputable section
abbrev Word := Fin 4
def fst (u : Word) : Bool := u.val.testBit 0
def snd (u : Word) : Bool := u.val.testBit 1
def encode (a b : Bool) : Word := if b then (if a then 3 else 2) else (if a then 1 else 0)

lemma enc1 (a b : Bool) : fst (encode a b)=a := by cases a <;> cases b <;> rfl
lemma enc2 (a b : Bool) : snd (encode a b)=b := by cases a <;> cases b <;> rfl

lemma orient (a b : Word) (p : I) :
    ∃ x y : Word, y<x ∧ ∃ r : I, ∀ F : Word → ℝ,
      (p:ℝ)*F a+(1-(p:ℝ))*F b=(r:ℝ)*F y+(1-(r:ℝ))*F x := by
  rcases lt_trichotomy a b with h|h|h
  · exact ⟨b,a,h,p,fun _ => rfl⟩
  · subst b
    by_cases ha : 0<a
    · refine ⟨a,0,ha,0,fun F => ?_⟩
      simp;ring
    refine ⟨3,a,(le_of_not_gt ha).trans_lt (by decide : (0:Word)<3),1,fun F => ?_⟩
    simp;ring
  refine ⟨a,b,h,⟨1-(p:ℝ),sub_nonneg.mpr p.property.2,sub_le_self _ p.property.1⟩,fun F => ?_⟩
  dsimp only
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}

def setWord (i j : ι) (u : Word) (z : Roll ι) : Roll ι :=
  Function.update (Function.update z i (fst u)) j (snd u)

def reduce (i j : ι) (x y : Word) (z : Roll ι) : Roll ι :=
  setWord i j (if z i then y else x) z

def column (p : Bias ι) (i j : ι) (F : Kernel ι) (u : Word) :=
  avg p (fun z => F (setWord i j u z))

lemma mean (h : i≠j) (p : Bias ι) (F : Kernel ι) :
    avg p (fun z => column p i j F (encode (z i) (z j)))=avg p F := by
  have he (z v : Roll ι) :
      setWord i j (encode (z i) (z j)) v = patch {i,j} v z := by
    funext a
    by_cases h1 : a=i
    · subst a
      simp [setWord,patch,h,enc1]
    by_cases h2 : a=j
    · subst a
      simp [setWord,patch,enc2]
    simp [setWord,patch,h1,h2]
  unfold column
  rw [interchange p p]
  simp only [he]
  exact patch_avg {i,j} p F

lemma binary (p : Bias ι) (i j : ι) (x y : Word) (r : I) (F : Kernel ι) :
    avg (Function.update p i r) (F ∘ reduce i j x y) =
      (r:ℝ)*column p i j F y+(1-(r:ℝ))*column p i j F x := by
  rw [refresh]
  simp only [Function.comp_apply,reduce,Function.update_self,↓reduceIte,Bool.false_eq_true,
    setWord,Function.update_idem]
  rfl

theorem select (h : i≠j) (p : Bias ι) (F G : Kernel ι) :
    ∃ x y : Word, y<x ∧ ∃ r : I,
      avg p F≤avg (Function.update p i r) (F ∘ reduce i j x y) ∧
      avg p G≤avg (Function.update p i r) (G ∘ reduce i j x y) := by
  obtain ⟨u,v,b,h1,h2⟩ := two_patterns p
    (fun z => column p i j F (encode (z i) (z j)))
    (fun z => column p i j G (encode (z i) (z j)))
  rw [mean h p F] at h1
  rw [mean h p G] at h2
  obtain ⟨x,y,hy,r,he⟩ := orient (encode (u i) (u j)) (encode (v i) (v j)) b
  refine ⟨x,y,hy,r,?_,?_⟩
  · rw [binary,←he];exact h1
  rw [binary,←he];exact h2

def Safe (F G : Kernel ι) :=
  ∀ (p : Bias ι) (k : ℕ) (a : I) (w : ℝ), IsGreatest (groupPairsValues (k+1)) w →
    min ((a:ℝ)^k*avg p F) ((1-(a:ℝ))^k*avg p G) ≤ w

theorem split {F G : Kernel ι} (h : i≠j)
    (he : ∀ x y : Word, y<x → Safe (F ∘ reduce i j x y) (G ∘ reduce i j x y)) :
    Safe F G := by
  intro p k a w hw
  obtain ⟨x,y,hy,r,h1,h2⟩ := select h p F G
  exact (min_le_min (mul_le_mul_of_nonneg_left h1 (pow_nonneg a.property.1 k))
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr a.property.2) k))).trans
      (he x y hy (Function.update p i r) k a w hw)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Cell
