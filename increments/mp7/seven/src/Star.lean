import GoodEdge
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S : Team}

def fringe (t : Tab) (p : Bias) (b : Bool) (i : Player) : Local 7 :=
  fun j z => outsideWeight t p i b j z ^ 2

lemma fringe_valid (t : Tab) (p : Bias) (b : Bool) (i : Player) :
    Valid (fringe t p b i) := by
  have hu := outside_valid t p i b
  exact ⟨fun j z => unit_sq (hu.bound j z),fun j x y he =>
    congrArg (fun u => u^2) (hu.seen j x y he)⟩

lemma outside_row (h : i ≠ j) (t : Tab) (p : Bias) (b : Bool) (z : Roll) :
    outsideWeight t p i b j z =
      bern (prob (p (spoke j i)) b) (responseAt t j (spoke j i) b z) := by
  let d := spoke j i
  have he (y : Roll) : output t j (swapIn i z y) = output t j (Function.update z d (y d)) := by
    unfold output
    congr 1
    funext a
    by_cases ha : i ∈ a.val.val
    · have hh : a.val=d := spoke_only h.symm a.property ha
      simp [swapIn,hh,d,spoke,h.symm]
    · have hh : a.val ≠ d := by
        intro hv
        apply ha
        rw [hv]
        simp [d,spoke,h.symm]
      simp [swapIn,ha,hh]
  unfold outsideWeight
  rw [if_neg h]
  simp only [he]
  change avg p (fun y => reply t j d b (y d) z) = _
  rw [avg_bit p d (fun c => reply t j d b c z) b]
  have h1 : dye b false=(!b) := by cases b <;> rfl
  have h2 : dye b true=b := by cases b <;> rfl
  unfold responseAt bern d
  dsimp only
  rw [h1,h2,add_comm]

lemma fringe_mean (h : i ≠ j) (ht : Admissible t) (p : Bias) (b : Bool) :
    avg p (fringe t p b i j) = (sig p ht j (spoke j i) b).U := by
  unfold fringe
  rw [show (fun z => outsideWeight t p i b j z ^ 2) =
        (fun z => (bern (prob (p (spoke j i)) b) (responseAt t j (spoke j i) b z))^2)
      by funext z; rw [outside_row h]]
  exact avg_right_row _ _ _ _ _

lemma star_le (t : Tab) (p : Bias) (i : Player) (b : Bool) (z : Roll) :
    centerEvent t p i b z ≤ ∏ j, outsideWeight t p i b j z := by
  let X (j : Player) (y : Roll) := person t b j (swapIn i z y)
  have hx (j : Player) (_ : j ∈ nbrs i) : Uses (extAt (nbrs i) j) (X j) := by
    intro x y h
    unfold X person output
    congr 2
    funext a
    by_cases ha : i ∈ a.val.val
    · have hn : a.val ∉ internal (nbrs i) := by
        intro hv
        exact Finset.notMem_erase _ _ ((Finset.mem_filter.mp hv).2 ha)
      have he := h a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property,hn⟩)
      simp [swapIn,ha,he]
    · simp [swapIn,ha]
  rw [←Finset.mul_prod_erase _ (fun j => outsideWeight t p i b j z) (Finset.mem_univ i),
    show outsideWeight t p i b i z=1 by simp [outsideWeight],one_mul]
  change _ ≤ ∏ j ∈ nbrs i, outsideWeight t p i b j z
  rw [Finset.prod_congr (Finset.Subset.antisymm (Finset.Subset.refl (nbrs i))
     (Finset.Subset.refl _)) (g:=fun j => avg p (X j))
    (fun j hj => by unfold outsideWeight;rw [if_neg (Finset.mem_erase.mp hj).1.symm];rfl),
    ←subset_indep p (nbrs i) _ (Finset.Subset.refl _) X hx]
  exact avg_mono p (fun y => win_le_raw t b (nbrs i) (swapIn i z y))

lemma star_sq (ht : Admissible t) (p : Bias) (i : Player) (b : Bool) :
    winMass t b p ^ 2 ≤ ∏ j ∈ nbrs i, (sig p ht j (spoke j i) b).U := by
  have he : ∀ z, centerEvent t p i b z ^ 2 ≤ (∏ j, fringe t p b i j z)*1 := by
    intro z
    unfold fringe
    rw [mul_one,Finset.prod_pow]
    exact pow_le_pow_left₀ (avg_nonneg (fun _ => Finset.prod_nonneg (fun _ _ =>
      (face_range _ _).1)) _) (star_le t p i b z) 2
  have hu := envelope (fringe_valid t p b i) _ zero_le_one he p
  unfold maxSq at hu
  have h1 : fringe t p b i i = fun _ => 1 := by funext z; simp [fringe,outsideWeight]
  rw [mul_one,←Finset.mul_prod_erase _ (fun j => avg p (fringe t p b i j)) (Finset.mem_univ i),
    h1,avg_one,one_mul] at hu
  unfold winMass
  rw [←avg_swap i p (win t b)]
  exact hu.trans_eq (Finset.prod_congr rfl fun j hj =>
    fringe_mean (Finset.mem_erase.mp hj).1.symm ht p b)

lemma star_bound (ht : Admissible t) (p : Bias) (i : Player) :
    (productScore p t)^2 ≤ 4 * ∏ j ∈ nbrs i, (sig p ht j (spoke j i) true).g2 := by
  have hh := mul_le_mul (star_sq ht p i true) (star_sq ht p i false) (sq_nonneg _)
    ((sq_nonneg _).trans (star_sq ht p i true))
  have he (j) : sig p ht j (spoke j i) false = (sig p ht j (spoke j i) true).rev :=
    sig_rev _ _ _ _ true
  simp only [he] at hh
  have hc : (nbrs i).card=6 := by unfold nbrs;rw [Finset.card_erase_of_mem (Finset.mem_univ i)];rfl
  unfold Signal.g2
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,hc]
  change (128*(winMass t true p*winMass t false p))^2 ≤ _
  linarith only [hh]

theorem Rising.at_most_three (h : Rising p t) (ht : Admissible t)
    (hi : ∀ j ∈ S, Lead p t j i) : S.card ≤ 3 := by
  have hS : S ⊆ nbrs i :=
    fun j hj => Finset.mem_erase.mpr ⟨(hi j hj).1,Finset.mem_univ _⟩
  let f (j : Player) := (sig p ht j (spoke j i) true).g2
  have hn (j : Player) : 0 ≤ f j := mul_nonneg (mul_nonneg (by norm_num) (Signal.U_nn _))
    (Signal.U_nn _)
  have hu : ∏ j ∈ nbrs i, f j ≤ ∏ j ∈ S, f j := by
    rw [←Finset.prod_sdiff hS]
    apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hn _)
    apply Finset.prod_le_one (fun _ _ => hn _)
    intro j _
    exact (Signal.g_cost _ (Signal.cost_nn _)).trans (by norm_num)
  have hv : ∏ j ∈ S, f j ≤ (9/16:ℝ)^S.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hn _)
    intro j hj
    have hx := (hi j hj).2
    rw [as_cost p ht] at hx
    exact (Signal.g_cost _ hx.le).trans (by norm_num)
  by_contra! h4
  have he := (star_bound ht p i).trans (mul_le_mul_of_nonneg_left
    (hu.trans (hv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 4 ≤ S.card by omega)))) (by norm_num))
  unfold Rising at h
  linarith only [he,pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
