import SignalMask
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def personMean (t : Tab) (p : Bias) (b : Bool) (i : Player) := avg p (person t b i)
def pairMean (t : Tab) (p : Bias) (b : Bool) (d : Axis) :=
  (∑ i ∈ d.val, personMean t p b i)/2

lemma mean_range (t : Tab) (p : Bias) (b : Bool) (i : Player) :
    personMean t p b i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨avg_nonneg (fun _ => (face_range _ _).1) _,
    (avg_mono p (fun z => (face_range b (output t i z)).2)).trans_eq (avg_one p)⟩
lemma mean_inv (t : Tab) (p : Bias) (b : Bool) (i : Player) :
    personMean t p (!b) i=1-personMean t p b i := by
  unfold personMean
  rw [←avg_compl]
  exact congrArg _ (funext fun z => person_flip t i b z)

lemma pairMean_range (t : Tab) (p : Bias) (b : Bool) (d : Axis) :
    pairMean t p b d ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := Finset.sum_nonneg (s:=d.val) (fun i _ => (mean_range t p b i).1)
  have h2 := Finset.sum_le_sum (s:=d.val) (fun i _ => (mean_range t p b i).2)
  rw [Finset.sum_const,d.property] at h2
  norm_num at h2
  unfold pairMean
  constructor <;> linarith only [h1,h2]

def atPair (t : Tab) (p : Bias) (d : Axis) : I :=
  ⟨pairMean t p true d,pairMean_range _ _ _ _⟩

lemma atPair_eq (t : Tab) (p : Bias) (b : Bool) (d : Axis) :
    prob (atPair t p d) b=pairMean t p b d := by
  cases b
  · change 1-pairMean t p true d=pairMean t p false d
    have he (i) : personMean t p false i=1-personMean t p true i :=
      mean_inv t p true i
    unfold pairMean
    simp only [he,Finset.sum_sub_distrib,Finset.sum_const,d.property,nsmul_eq_mul]
    norm_num
    ring
  · rfl

lemma atPair_sq (t : Tab) (p : Bias) (b : Bool) (d : Axis) :
    (∏ i ∈ d.val, personMean t p b i) ≤ prob (atPair t p d) b ^ 2 := by
  obtain ⟨i,j,hij,hd⟩ := Finset.card_eq_two.mp d.property
  rw [atPair_eq,pairMean,hd,Finset.sum_insert (by simp [hij]),
    Finset.prod_insert (by simp [hij]),Finset.sum_singleton,Finset.prod_singleton]
  exact first_pairs

variable {F P : Batch} {p q : Bias} {t : Tab} {w : ℝ}

theorem Matched.bound (h : Matched P) (t : Tab) (p : Bias) (b : Bool) :
    avg p (raw t b (vertices P)) ≤ probSet (atPair t p) b P := by
  apply le_of_sq_le_sq _ (Finset.prod_nonneg fun _ _ => prob_nonneg _ _)
  refine (group_first t p b (vertices P)).trans ?_
  change (∏ i ∈ vertices P, personMean t p b i) ≤ (∏ d ∈ P, prob (atPair t p d) b)^2
  rw [h.nodes,←Finset.prod_pow]
  exact Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun i _ => (mean_range _ _ _ i).1))
    (fun d _ => atPair_sq _ _ _ _)

namespace Layout
variable (s : Layout p t)

def helper := requireAll s.leftOver (!s.b)
def reduced : Bias := fun d =>
  if d∈s.A then p d else if d∈s.pairsAll then atPair s.helper p d else 0
def finalTable := requireAll s.newGraph s.b

lemma reduced_old (d : Axis) (hd : d ∈ s.A) : s.reduced d=p d := by simp [reduced,hd]

lemma reduced_pair (h : Least p t (value 7) w) {d : Axis} (hd : d ∈ s.pairsAll) :
    s.reduced d=atPair s.helper p d := by
  have he := Finset.disjoint_right.mp (s.new_disjoint h) hd
  simp [reduced,hd,he]

lemma reduced_live : live s.reduced ⊆ s.newGraph := by
  intro d hd
  by_contra hn
  have h1 : d ∉ s.A := fun h0 => hn (Finset.mem_union_left _ h0)
  have h2 : d ∉ s.pairsAll := fun h0 => hn (Finset.mem_union_right _ h0)
  simp [mem_live,reduced,h1,h2] at hd

lemma helper_bound (h : Least p t (value 7) w) (b : Bool) (hp : P ⊆ s.pairsAll) :
    avg p (raw s.helper b (vertices P)) ≤ probSet s.reduced b P := by
  refine ((s.all_matched.subset hp).bound s.helper p b).trans_eq ?_
  apply Finset.prod_congr rfl
  intro d hd
  rw [s.reduced_pair h (hp hd)]

lemma fewer_live (h : Least p t (value 7) w) : (live s.reduced).card < (live p).card :=
  (Finset.card_le_card s.reduced_live).trans_lt (s.fewer h)

end Layout
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
