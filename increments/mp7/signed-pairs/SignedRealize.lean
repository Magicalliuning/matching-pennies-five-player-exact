import SignedPair

/-! Filling in omitted players with independent pairs. The surviving
players may still use every original die that they see. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
open BinaryReduction BinaryReduction.Rigidity MeasureTheory
noncomputable section
variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} {d : Die n}

def copy (t : Table n) (d : Die n) : Table n :=
  fun i z => if hi : i∈d.val then if z ⟨d,hi⟩ then 1 else 0 else t i z

lemma pin_omit (p : Die n → I) (t : Table n) (b c : Bool) (hd : Disjoint d.val S) :
    col (pin p d c) t S b=col p t S b := by
  unfold col avg
  rw [←finite_integral _ (unanimous t S b),←finite_integral _ (unanimous t S b)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  apply Finset.prod_congr rfl
  intro i hi
  apply congrArg (face b)
  apply congrArg (t i)
  funext e
  have hn : e.val≠d := fun h => Finset.disjoint_right.mp hd hi (h ▸ e.property)
  simp only [bits,pin,Function.update_of_ne hn]

lemma copy_fixed (p : Die n → I) (t : Table n) (b c : Bool) (hd : Disjoint d.val S) :
    col (pin p d c) (copy t d) (d.val ∪ S) b =
      (if c=b then (1:ℝ) else 0)*col p t S b := by
  rw [←pin_omit p t b c hd]
  unfold col avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good (pin p d c) z).eq_or_lt with h0|h0
  · rw [←h0,zero_mul,zero_mul,mul_zero]
  have hc : z d=c := by
    have hh := support.mp h0 d
    cases c <;> cases hz : z d <;> simp [pin,hz,prob] at hh ⊢
  have he (i : Fin n) (hi : i∈d.val) :
      face b (copy t d i fun e => z e.val)=if c=b then (1:ℝ) else 0 := by
    rw [copy,dif_pos hi]
    cases b <;> cases c <;> simp [face,hc]
  have hr : unanimous (copy t d) S b=unanimous t S b := by
    funext y
    apply Finset.prod_congr rfl
    intro i hi
    simp [copy,Finset.disjoint_right.mp hd hi]
  have h1 : unanimous (copy t d) (d.val∪S) b z =
      (if c=b then (1:ℝ) else 0)*unanimous t S b z := by
    rw [←hr,unanimous,Finset.prod_union hd,Finset.prod_congr rfl he,Finset.prod_const,d.property]
    change (if c=b then (1:ℝ) else 0)^2 * unanimous (copy t d) S b z = _
    split <;> norm_num
  rw [h1];ring

theorem pair_copy (p : Die n → I) (t : Table n) (a : I) (hd : Disjoint d.val S)
    (b : Bool) :
    col (Function.update p d a) (copy t d) (d.val∪S) b=prob a b*col p t S b := by
  have hu (c : Bool) : pin (Function.update p d a) d c=pin p d c := by simp [pin]
  conv_lhs => unfold col;rw [avg_split _ d,hu,hu,Function.update_self]
  change (1-(a:ℝ))*col (pin p d false) (copy t d) (d.val∪S) b +
    (a:ℝ)*col (pin p d true) (copy t d) (d.val∪S) b=_
  rw [copy_fixed p t b false hd,copy_fixed p t b true hd]
  cases b <;> simp [prob]

lemma pad (p : Die n → I) (t : Table n) (a : I) (k : ℕ)
    (hc : n=S.card+2*k) :
    ∃ (q : Die n → I) (u : Table n), ∀ b, col q u Finset.univ b=(prob a b)^k*col p t S b := by
  induction k generalizing S p t with
  | zero =>
    have he : S=Finset.univ := Finset.eq_univ_of_card S (by simpa using hc.symm)
    exact ⟨p,t,fun b => by simp [he]⟩
  | succ k ih =>
    have h2 : 1<Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin];omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h2
    let d : Die n := ⟨{i,j},by simp [hij]⟩
    have hd : Disjoint d.val S := by
      change Disjoint ({i,j}:Finset (Fin n)) S
      simp [Finset.mem_compl.mp hi,Finset.mem_compl.mp hj]
    have h3 : n=(d.val∪S).card+2*k := by
      rw [Finset.card_union_of_disjoint hd,d.property];omega
    obtain ⟨q,u,hu⟩ := ih (S:=d.val∪S) (Function.update p d a) (copy t d) h3
    refine ⟨q,u,fun b => ?_⟩
    rw [hu,pair_copy p t a hd,pow_succ,mul_assoc]

theorem realize (p : Die n → I) (t : Table n) (a : I) (k : ℕ)
    (hc : n=S.card+2*k) :
    ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      probAllHeads f=(a:ℝ)^k*col p t S true ∧
      probAllTails f=(1-(a:ℝ))^k*col p t S false := by
  obtain ⟨q,u,hu⟩ := pad p t a k hc
  refine ⟨bprofile q u,bprofile_meas _ _,?_,?_⟩
  · rw [head_eq];exact hu true
  rw [tail_eq];exact hu false

end
end OMA.S_matching_pennies_pairwise_shared_dice.SignedPair
