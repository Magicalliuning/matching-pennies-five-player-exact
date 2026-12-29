import InformationGame

/-! Erasing a sign-decoding edge and its two endpoints. Other inputs
remain in the probability space, including private boundary inputs. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Information
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {n : ℕ} {P Q : Outcome n → ℝ} {e d : Die n} {S : Finset (Fin n)}

def flip (e : Die n) : Outcome n ≃ Outcome n where
  toFun z := Function.update z e (!(z e))
  invFun z := Function.update z e (!(z e))
  left_inv := by intro z;funext d;by_cases hd : d=e <;> simp [hd]
  right_inv := by intro z;funext d;by_cases hd : d=e <;> simp [hd]

def relabel (e : Die n) (Q : Outcome n → ℝ) (z : Outcome n) := Q (flip e z)

lemma relabel_law (h : Law Q) (e : Die n) : Law (relabel e Q) := by
  exact ⟨fun z => h.nn _,(Equiv.sum_comp (flip e) Q).trans h.total⟩

lemma relabel_entropy (Q : Outcome n → ℝ) (e : Die n) :
    entropy (relabel e Q)=entropy Q :=
  Equiv.sum_comp (flip e) (fun z => -(Q z*Real.log (Q z)))

lemma relabel_other (Q : Outcome n → ℝ) (h : d≠e) :
    marginal (relabel e Q) d=marginal Q d := by
  funext b
  refine Eq.trans ?_ (Equiv.sum_comp (flip e) (fun z => if z d=b then Q z else 0))
  apply Finset.sum_congr rfl
  intro z _
  simp [relabel,flip,h]

lemma relabel_here (Q : Outcome n → ℝ) (e : Die n) (b : Bool) :
    marginal (relabel e Q) e b=marginal Q e (!b) := by
  refine Eq.trans ?_ (Equiv.sum_comp (flip e) (fun z => if z e=(!b) then Q z else 0))
  apply Finset.sum_congr rfl
  intro z _
  simp [relabel,flip]

def edgeEntropy (P Q : Outcome n → ℝ) (s : ℝ) (e : Die n) :=
  entropy (mixLaw (marginal P e) (marginal Q e) s)

theorem sign_change (P Q : Outcome n → ℝ) (s : ℝ) (e : Die n) :
    potential P Q s-potential P (relabel e Q) s =
    edgeEntropy P Q s e-edgeEntropy P (relabel e Q) s e := by
  have hh : (∑ d∈Finset.univ.erase e, edgeEntropy P (relabel e Q) s d) =
      ∑ d∈Finset.univ.erase e, edgeEntropy P Q s d := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [edgeEntropy,relabel_other Q (Finset.mem_erase.mp hd).1]; rfl
  change ((∑ d, edgeEntropy P Q s d)-mix s (entropy P) (entropy Q)) -
    ((∑ d, edgeEntropy P (relabel e Q) s d) -
      mix s (entropy P) (entropy (relabel e Q)))=_
  rw [relabel_entropy,←Finset.add_sum_erase _ _ (Finset.mem_univ e),
    ←Finset.add_sum_erase _ (edgeEntropy P (relabel e Q) s) (Finset.mem_univ e),hh]
  ring

def Hits (S : Finset (Fin n)) (P Q : Outcome n → ℝ) :=
  ∀ x, 0<P x → ∀ y, 0<Q y → ∀ i∈S, ∃ d : Die n, i∈d.val ∧ x d=true ∧ y d=false

def Decodes (e : Die n) (P Q : Outcome n → ℝ) :=
  (∀ z, 0<P z → z e=true) ∧ (∀ z, 0<Q z → z e=false)

lemma const_bit {b : Bool} (h : Law P) (hs : ∀ z, 0<P z → z e=b) :
    marginal P e = fun c => if b=c then 1 else 0 := by
  funext c
  have eq : marginal P e c=∑ z, if b=c then P z else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    rcases (h.nn z).eq_or_lt with hx|hx
    · simp [←hx]
    rw [hs z hx]
  rw [eq]
  by_cases h₀ : b=c <;> simp [h₀,h.total]

def bitEntropy (s : ℝ) := -(s*Real.log s)-((1-s)*Real.log (1-s))
def excess (S : Finset (Fin n)) (P Q : Outcome n → ℝ) (s : ℝ) :=
  potential P Q s - (S.card:ℝ)/2*bitEntropy s

theorem edge_step (hp : Law P) (hq : Law Q) (h : Decodes e P Q) (s : ℝ) :
    potential P Q s=potential P (relabel e Q) s+bitEntropy s := by
  have ht : marginal (relabel e Q) e=fun b => if true=b then 1 else 0 := by
    funext b
    rw [relabel_here,const_bit hq h.2]
    cases b <;> simp
  have he := sign_change P Q s e
  unfold edgeEntropy entropy at he
  rw [const_bit hp h.1,const_bit hq h.2,ht] at he
  norm_num [Fintype.sum_bool,mixLaw,mix] at he
  unfold bitEntropy
  linarith only [he]

theorem pair_invariant (hp : Law P) (hq : Law Q) (h : Decodes e P Q)
    (hc : Hits S P Q) (he : e.val⊆S) :
    Law (relabel e Q) ∧ Hits (S \ e.val) P (relabel e Q) ∧
    (∀ y, 0<relabel e Q y → y e=true) ∧
    ∀ s : ℝ, excess S P Q s=excess (S \ e.val) P (relabel e Q) s := by
  refine ⟨relabel_law hq e,?_,?_,?_⟩
  · intro x hx y hy i hi
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨d,hd,hdx,hdy⟩ := hc x hx (flip e y) hy i h1
    have hne : d≠e := fun hu => h2 (hu ▸ hd)
    exact ⟨d,hd,hdx,by simpa [flip,hne] using hdy⟩
  · intro y hy
    have hh := h.2 (flip e y) hy
    simpa [flip] using hh
  intro s
  have h0 : 2≤S.card := e.property ▸ Finset.card_le_card he
  unfold excess
  rw [edge_step hp hq h,Finset.card_sdiff_of_subset he,e.property,Nat.cast_sub h0]
  push_cast
  ring

end
end OMA.S_matching_pennies_pairwise_shared_dice.Information
