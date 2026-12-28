import PetalCharge
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {i j : Player} {S U T : Team} {b : Bool} {g : Kernel} {z : ℝ}

def probRow (p : Bias) (i : Player) (b : Bool) (j : Player) := prob (p (spoke i j)) b
def weightRow (p : Bias) (t : Tab) (i : Player) (b : Bool) (x : Roll) (j : Player) :=
  outsideWeight t p i b j x
def outsideMass (t : Tab) (p : Bias) (i : Player) (b : Bool) (S : Team) (x : Roll) :=
  avg p (fun y => raw t b S (swapIn i x y))

lemma row_ok (p : Bias) (i : Player) (b : Bool) (j : Player) :
    probRow p i b j ∈ Set.Icc (0:ℝ) 1 := prob_range _ _
lemma wt_ok (p : Bias) (t : Tab) (i : Player) (b : Bool) (x : Roll) (j : Player) :
    weightRow p t i b x j ∈ Set.Icc (0:ℝ) 1 := (outside_valid t p i b).bound j x

open Classical in
def requests (t : Tab) (i : Player) (b : Bool) (S : Team) (x : Roll) : Team :=
  S.filter fun j => ∀ y, person t b j (swapIn i x y)=lamp (spoke i j) b y

lemma request_mem {x : Roll} :
    j ∈ requests t i b S x ↔
      j ∈ S ∧ ∀ y, person t b j (swapIn i x y)=lamp (spoke i j) b y := by
  classical
  simp only [requests,Finset.mem_filter]

lemma request_set (t : Tab) (i : Player) (b : Bool) (S : Team) (x : Roll) :
    requests t i b S x ⊆ S := fun _ h => (request_mem.mp h).1

lemma request_wt (hi : i ∉ S) {x : Roll} (hj : j ∈ requests t i b S x) (p : Bias) :
    weightRow p t i b x j=probRow p i b j := by
  obtain ⟨hs,he⟩ := request_mem.mp hj
  have hh : i ≠ j := by intro h;exact hi (h ▸ hs)
  rw [weightRow,outsideWeight,if_neg hh]
  change avg p (fun y => person t b j (swapIn i x y))=_
  rw [funext he,lamp_mass];rfl

lemma neighbors (hi : i ∉ S) : S ⊆ nbrs i := by
  intro a ha
  exact Finset.mem_erase.mpr ⟨fun he => hi (he ▸ ha),Finset.mem_univ _⟩

lemma star_form (ht : Admissible t) (hi : i ∉ S) (x : Roll) (p : Bias) (b : Bool) :
    outsideMass t p i b S x=whole S (weightRow p t i b x) ∧
      ((∀ y, raw t b S (swapIn i x y)=0) ∨
        ∀ y, raw t b S (swapIn i x y)=beam i b (requests t i b S x) y) := by
  classical
  by_cases hbad : ∃ j ∈ S, ∀ y, person t b j (swapIn i x y)=0
  · obtain ⟨j,hj,he⟩ := hbad
    have h0 (y : Roll) : raw t b S (swapIn i x y)=0 := Finset.prod_eq_zero hj (he y)
    have h1 : weightRow p t i b x j=0 := by
      rw [weightRow,outsideWeight,if_neg (show i≠j from fun he => hi (he ▸ hj))]
      change avg p (fun y => person t b j (swapIn i x y))=_
      simp only [he,avg_const]
    refine ⟨?_,.inl h0⟩
    rw [whole,Finset.prod_eq_zero hj h1,outsideMass]
    simp only [h0,avg_const]
  push Not at hbad
  have hrow (j : Player) (hj : j ∈ S) (h : j ∉ requests t i b S x) :
      ∀ y, person t b j (swapIn i x y)=1 := by
    rcases response_cases ht (show i≠j from fun he => hi (he ▸ hj)) x b with q|q|q
    · obtain ⟨y,hy⟩ := hbad j hj
      exact (hy (q y)).elim
    · exact q
    · exact (h (request_mem.mpr ⟨hj,q⟩)).elim
  have hcol (y : Roll) : raw t b S (swapIn i x y)=beam i b (requests t i b S x) y := by
    change (∏ j ∈ S, person t b j (swapIn i x y))=_
    rw [← Finset.prod_subset (request_set t i b S x) (fun j hj hn => hrow j hj hn y)]
    exact Finset.prod_congr rfl fun _ hj => (request_mem.mp hj).2 y
  refine ⟨?_,.inr hcol⟩
  have hf (j : Player) (hj : j ∈ S) (hn : j ∉ requests t i b S x) :
      weightRow p t i b x j=1 := by
    rw [weightRow,outsideWeight,if_neg (show i≠j from fun he => hi (he ▸ hj))]
    change avg p (fun y => person t b j (swapIn i x y))=_
    simp only [hrow j hj hn,avg_one]
  rw [outsideMass,funext hcol,beam_mass p b ((request_set _ _ _ _ _).trans (neighbors hi)),
    whole,←Finset.prod_subset (request_set t i b S x) hf]
  exact Finset.prod_congr rfl fun _ hj => (request_wt hi hj p).symm

lemma avg_star (ht : Admissible t) (hi : i ∉ S) (p : Bias) (b : Bool) :
    avg p (fun x => whole S (weightRow p t i b x))=avg p (raw t b S) := by
  rw [←avg_swap i p (raw t b S)]
  exact congrArg (avg p) (funext fun x => (star_form ht hi x p b).1.symm)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
