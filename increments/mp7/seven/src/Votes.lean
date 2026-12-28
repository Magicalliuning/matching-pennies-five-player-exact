import Cylinders

/-! Every score above 4/(3√3) in the normalized product requires
a large one-coordinate overlap at each vertex. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {i j k : Player} {p : Bias} {t : Tab} {S T : Team}

def ratio (t : Tab) (p : Bias) (i : Player) (b : Bool) (S : Team) :=
  (cylinder t p i b S)^2 / comparison p i b S

lemma ratio_nn (t : Tab) (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) :
    0 ≤ ratio t p i b S := by
  have h := cyl_range t p b hs
  exact div_nonneg (sq_nonneg _) (h.1.trans h.2)

lemma ratio_exact (t : Tab) (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) :
    comparison p i b S * ratio t p i b S = (cylinder t p i b S)^2 := by
  have h := cyl_range t p b hs
  unfold ratio
  by_cases he : comparison p i b S = 0
  · have hz := le_antisymm (h.2.trans_eq he) h.1
    rw [he,hz];norm_num
  exact mul_div_cancel₀ _ he

lemma ratio_le (t : Tab) (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) :
    ratio t p i b S ≤ cylinder t p i b S := by
  have h := cyl_range t p b hs
  unfold ratio
  rcases (h.1.trans h.2).eq_or_lt with he|he
  · rw [← he,div_zero]; exact h.1
  rw [div_le_iff₀ he,sq]
  exact mul_le_mul_of_nonneg_left h.2 h.1

lemma maxima (t : Tab) (p : Bias) (i : Player) (b : Bool) :
    ∃ S ⊆ nbrs i, LocalBound t p p i b (ratio t p i b S) := by
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image ((nbrs i).powerset) (ratio t p i b)
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hs := Finset.mem_powerset.mp hS
  refine ⟨S,hs,ratio_nn _ _ _ hs, fun T hT => ?_⟩
  have hh := cyl_range t p b hT
  rw [← ratio_exact t p b hT]
  exact mul_le_mul_of_nonneg_left (hm T (Finset.mem_powerset.mpr hT)) (hh.1.trans hh.2)

lemma ratios_disjoint (t : Tab) (p : Bias) (hs : S ⊆ nbrs i) (ht : T ⊆ nbrs i)
    (h : Disjoint S T) :
    27 * (ratio t p i true S * ratio t p i false T) ≤ 4 := by
  have h1 := cyl_range t p true hs
  have h2 := cyl_range t p false ht
  have h0 := scalar_cyl h1 h2 (cmp_one p true hs) (cmp_one p false ht)
    (cyl_sum t p hs ht h)
  have hu := mul_nonneg (h1.1.trans h1.2) (h2.1.trans h2.2)
  unfold ratio
  rw [div_mul_div_comm,← mul_pow,← mul_div_assoc]
  rcases hu.eq_or_lt with he|he
  · rw [← he,div_zero]; norm_num
  exact (div_le_iff₀ he).mpr h0

def productScore (p : Bias) (t : Tab) := 128*(headPoly p t * tailPoly p t)
def Vote (t : Tab) (p : Bias) (i j : Player) : Prop :=
  i ≠ j ∧ (productScore p t)^2 ≤
    4 * (cylinder t p i true {j} * cylinder t p i false {j})

lemma votes (ht : Admissible t) (h : 16 < 27*(productScore p t)^2) (i : Player) :
    ∃ j, Vote t p i j := by
  obtain ⟨S,hs,hS⟩ := maxima t p i true
  obtain ⟨T,ht',hT⟩ := maxima t p i false
  have hbound : (productScore p t)^2 ≤ 4*(ratio t p i true S * ratio t p i false T) := by
    unfold productScore
    linarith only [local_product ht hS hT]
  have hn : ¬ Disjoint S T := by
    intro hd
    linarith only [hbound,h,ratios_disjoint t p hs ht' hd]
  obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp hn
  have h1 := (ratio_le t p true hs).trans
    (cyl_mono t p i true (Finset.singleton_subset_iff.mpr hj))
  have h2 := (ratio_le t p false ht').trans
    (cyl_mono t p i false (Finset.singleton_subset_iff.mpr hj'))
  exact ⟨j,(Finset.mem_erase.mp (hs hj)).1.symm,hbound.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hT.1 (hS.1.trans h1)) (by norm_num))⟩

lemma odd_path (f : Player → Player) (h : ∀ i, i ≠ f i) :
    ∃ i, f (f i) ≠ i := by
  by_contra! hinv
  let A := Finset.univ.filter fun i => i < f i
  let B := Finset.univ.filter fun i => f i < i
  have he : A.image f = B := by
    ext i
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hinv];exact (Finset.mem_filter.mp hj).2⟩
    · intro hx
      exact Finset.mem_image.mpr ⟨f i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [hinv];exact (Finset.mem_filter.mp hx).2⟩,hinv i⟩
  have hc : B.card = A.card := by
    rw [← he]
    exact Finset.card_image_of_injective _ (Function.LeftInverse.injective (g:=f) hinv)
  have hu : A ∪ B = Finset.univ := by
    ext i
    simp only [Finset.mem_union,A,B,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact lt_or_gt_of_ne (h i)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (asymm (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hi').2
  have hk := Finset.card_union_of_disjoint hd
  rw [hu,hc,Finset.card_univ] at hk
  change 7 = A.card + A.card at hk
  omega

theorem high_path (ht : Admissible t) (h : 16 < 27*(productScore p t)^2) :
    ∃ r : Triangle, Vote t p r.i r.j ∧ Vote t p r.j r.k := by
  choose f hf using votes ht h
  obtain ⟨i,hi⟩ := odd_path f (fun i => (hf i).1)
  exact ⟨⟨i,f i,f (f i),(hf i).1,(hf (f i)).1,hi⟩,hf i,hf (f i)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
