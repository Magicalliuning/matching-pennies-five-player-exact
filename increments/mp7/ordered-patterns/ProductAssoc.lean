import CellAverage

/-! Harris's inequality on a finite biased binary cube. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
open BinaryReduction (I)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Kernel ι}

def live (p : Bias ι) := Finset.univ.filter fun d => 0<(p d:ℝ) ∧ (p d:ℝ)<1

lemma remove {p : Bias ι} {j : ι} (hj : j∈live p) (b : Bool) :
    (live (Cell.pin p j b)).card < (live p).card := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    by_cases he : i=j
    · subst i
      cases b <;> simp [live,Cell.pin] at hi
    apply Finset.mem_filter.mpr
    obtain ⟨h0,h1⟩ := Finset.mem_filter.mp hi
    rw [Cell.pin,Function.update_of_ne he] at h1
    exact ⟨h0,h1⟩
  exact fun h => by have hh := h hj;cases b <;> simp [live,Cell.pin] at hh

lemma deterministic {p : Bias ι} (h : live p=∅) :
    ∃ x : Roll ι, ∀ f : Kernel ι, avg p f=f x := by
  let x := fun i => decide (p i=1)
  have hc (i) : (p i:ℝ)=0 ∨ (p i:ℝ)=1 := by
    by_contra! he
    have h1 : i∈live p := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(p i).property.1.lt_of_ne he.1.symm,(p i).property.2.lt_of_ne he.2⟩
    simp [h] at h1
  have hc' (i) : p i=0 ∨ p i=1 :=
    (hc i).imp (fun he => Subtype.ext he) (fun he => Subtype.ext he)
  have hm : mass p x=1 := by
    apply Finset.prod_eq_one
    intro i _
    rcases hc' i with hi|hi <;> simp [BinaryReduction.Rigidity.prob,x,hi]
  refine ⟨x,?_⟩
  intro f
  rw [avg,Finset.sum_eq_single x,hm,one_mul]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have hz : BinaryReduction.Rigidity.prob (p i) (y i)=0 := by
      rcases hc' i with hp|hp <;> cases he : y i <;>
        simp [he,x,hp,BinaryReduction.Rigidity.prob] at hi ⊢
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) hz) _
  simp

lemma down_up (h : Monotone F) (p : Bias ι) (i : ι) :
    avg (Cell.pin p i false) F ≤ avg (Cell.pin p i true) F := by
  rw [Cell.fixed,Cell.fixed]
  apply avg_mono
  intro z
  apply h
  intro j
  by_cases hj : j=i
  · simp [hj]
  simp [hj]

lemma two (q : I) {a b c d : ℝ} (ha : a≤b) (hc : c≤d) :
    ((1-(q:ℝ))*a+q*b)*((1-(q:ℝ))*c+q*d)≤(1-(q:ℝ))*(a*c)+q*(b*d) := by
  have h := mul_nonneg (mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc))
  linarith only [h]

theorem harris (h : Monotone F) (k : Monotone G) (p : Bias ι) :
    avg p F * avg p G ≤ avg p (fun x => F x*G x) := by
  by_cases he : live p=∅
  · obtain ⟨x,hx⟩ := deterministic he
    rw [hx,hx,hx]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have h0 := harris h k (Cell.pin p i false)
  have h1 := harris h k (Cell.pin p i true)
  rw [Cell.avg_split p i F, Cell.avg_split p i G, Cell.avg_split p i (fun x => F x*G x)]
  exact (two (p i) (down_up h p i) (down_up k p i)).trans
    (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (p i).property.2))
      (mul_le_mul_of_nonneg_left h1 (p i).property.1))
termination_by (live p).card
decreasing_by all_goals exact remove hi _

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Ordered
