import WireBudget

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {b : Bool} {f : Kernel} {L : Batch}

def Falls (b : Bool) (f : Kernel) := ∀ x y, Towards b x y → f y ≤ f x
lemma raw_falls (h : Admissible t) (G : Team) (b : Bool) :
    Falls b (raw t (!b) G) := by
  intro x y he
  apply Towards.on_team _ h
  intro d hh
  cases hx : x d
  · cases b
    · exact False.elim (by have h1 := he d hx; rw [h1] at hh; contradiction)
    · rfl
  · cases b
    · rfl
    · exact False.elim (by have h1 := he d hx; rw [h1] at hh; contradiction)

lemma pin_mass_eq (p : Bias) (d : Axis) (b : Bool) (f : Kernel) :
    avg p (fun z => lamp d b z*f z) = prob (p d) b*avg (pin p d b) f := by
  have hg (c : Bool) :
      avg (pin p d c) (fun z => lamp d b z*f z) =
        (if c=b then 1 else 0)*avg (pin p d c) f := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rcases (mass_good (pin p d c) z).eq_or_lt with hz|hz
    · rw [←hz,zero_mul,zero_mul,mul_zero]
    · simp only [lamp,support_pin_eq hz];ring
  rw [avg_split p d,hg,hg]
  cases b <;> simp [prob]

lemma avg_tighter (hf : Falls b f) (p : Bias) (d : Axis) :
    avg (pin p d b) f ≤ avg p f := by
  rw [←Extra.update_pin]
  apply avg_mono
  intro z
  apply hf
  intro a ha
  by_cases h : a=d <;> simp [h,ha]

lemma probSet_pin (h : d ∉ L) (p : Bias) (b c : Bool) :
    probSet (pin p d b) c L = probSet p c L := by
  apply Finset.prod_congr rfl
  intro a ha
  simp only [pin,Function.update_of_ne (show a ≠ d from fun he => h (he ▸ ha))]

lemma against (hf : Falls b f) (p : Bias) (L : Batch) :
    avg p (fun z => stamp b L z*f z) ≤ probSet p b L * avg p f := by
  induction L using Finset.induction_on generalizing p with
  | empty => simp [stamp,probSet]
  | @insert d L hd ih =>
    have he (z : Roll) : stamp b (insert d L) z*f z =
        lamp d b z*(stamp b L z*f z) := by rw [stamp,Finset.prod_insert hd,mul_assoc];rfl
    rw [funext he,pin_mass_eq,show probSet p b (insert d L)=prob (p d) b*probSet p b L from
      Finset.prod_insert hd,mul_assoc]
    have hh := ih (pin p d b)
    rw [probSet_pin hd] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (avg_tighter hf p d) (Finset.prod_nonneg (fun _ _ => prob_nonneg _ _)))) (prob_nonneg _ _)

lemma strict_against (hf : Falls b f) (hL : L ⊆ live p) (he : e ∈ L)
    (hh : avg (pin p e b) f < avg p f) :
    avg p (fun z => stamp b L z*f z) < probSet p b L * avg p f := by
  have eq (z : Roll) : stamp b L z*f z =
      lamp e b z*(stamp b (L.erase e) z*f z) := by
    rw [stamp,←Finset.mul_prod_erase L _ he,mul_assoc];rfl
  have h1 := against hf (pin p e b) (L.erase e)
  rw [probSet_pin (Finset.notMem_erase _ _)] at h1
  have h2 := mul_lt_mul_of_pos_left hh (probSet_live ((Finset.erase_subset e L).trans hL) b)
  have he' : probSet p b L = prob (p e) b * probSet p b (L.erase e) :=
    (Finset.mul_prod_erase L _ he).symm
  rw [funext eq,pin_mass_eq,he',mul_assoc]
  exact mul_lt_mul_of_pos_left (h1.trans_lt h2) (prob_live (hL he) _).1

lemma update_support (hd : d ∈ live p) {z : Roll} (hz : 0 < mass p z) (b : Bool) :
    0 < mass p (Function.update z d b) := by
  apply support.mpr
  intro a
  by_cases h : a=d
  · subst a;rw [Function.update_self];exact (prob_live hd b).1
  · rw [Function.update_of_ne h];exact support.mp hz a

lemma strict_raw (h : Least p t (value 7) w) (hd : d ∈ live p) (he : e ∈ live p)
    (hne : e ≠ d) (b : Bool) :
    avg (pin p e b) (raw t (!b) d.valᶜ) < avg p (raw t (!b) d.valᶜ) := by
  obtain ⟨z,hz,_,he',hw,i,_,hi,hx⟩ := h.pivot he hd hne (!b)
  let y := Function.update z e (!b)
  have heq : z e=b := by cases b <;> cases hz' : z e <;> simp [hz'] at he' ⊢
  have hy : 0 < mass p y := update_support he hz _
  have hh : raw t (!b) d.valᶜ y=1 := by
    apply Finset.prod_eq_one
    intro a _
    unfold y
    rw [hw a]
    cases b <;> simp [face]
  have hh' : raw t (!b) d.valᶜ (Function.update y e b)=0 := by
    have ht : Function.update y e b=z := by
      unfold y
      rw [Function.update_idem]
      rw [←heq,Function.update_eq_self]
    rw [ht]
    apply Finset.prod_eq_zero (Finset.mem_compl.mpr hi)
    rw [hw i] at hx
    rcases (show output t i z=0 ∨ output t i z=1 from h.admissible.2 i _) with h0|h0 <;>
      cases b <;> simp [h0,face] at hx ⊢
  rw [←Extra.update_pin]
  unfold avg
  apply Finset.sum_lt_sum
  · intro x _
    apply mul_le_mul_of_nonneg_left _ (mass_good p x)
    apply raw_falls h.admissible
    intro a ha
    by_cases hua : a=e <;> simp [hua,ha]
  · refine ⟨y,Finset.mem_univ _,?_⟩
    dsimp only
    rw [hh,hh',mul_one,mul_zero]
    exact hy

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
