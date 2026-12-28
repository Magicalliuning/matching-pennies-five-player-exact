import CubeLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p q : Bias} {t : Tab} {S : Team} {i : Player} {b : Bool}
  {X Y : Kernel} {F : Local 7} {c : ℝ}

def wrap (p : Bias) (S : Team) (F : Local 7) : Local 7 :=
  fun j z => if j∈S then avg p (fun y => F j (patch (internal S) y z)) else 1

lemma wrap_ok (h : Valid F) (p : Bias) (S : Team) : Valid (wrap p S F) := by
  constructor
  · intro i z
    rw [wrap]
    split
    · exact Soft.avg_unit _ (fun _ => h.bound _ _)
    exact ⟨zero_le_one,le_rfl⟩
  · intro i z y he
    rw [wrap,wrap]
    congr 1
    apply congrArg (avg p)
    funext x
    exact h.seen i _ _ (fun d hd => by simp only [patch,he d hd])

lemma wrap_row (h : Valid F) (p : Bias) (S : Team) (z : Roll) :
    avg p (fun y => ∏ j ∈ S, F j (patch (internal S) y z))=∏ j, wrap p S F j z := by
  unfold wrap
  rw [←Finset.prod_filter,show Finset.univ.filter (fun j => j∈S)=S by ext;simp]
  apply subset_indep p S S (Finset.Subset.refl _) (fun j y => F j (patch (internal S) y z))
  intro j hj x v hv
  apply h.seen
  intro d hd
  by_cases hu : d∈internal S
  · simp only [patch,hu,↓reduceIte]
  simp only [patch,if_neg hu,hv d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hu⟩)]

lemma wrap_max (p : Bias) (S : Team) (F : Local 7) :
    maxSq p (wrap p S F)=∏ j ∈ S, avg p (F j) := by
  have he (j : Player) : avg p (wrap p S F j) = if j ∈ S then avg p (F j) else 1 := by
    unfold wrap
    by_cases hj : j∈S
    · simp only [if_pos hj]
      rw [avg_comm p]
      exact patch_avg (internal S) _ (F j)
    simp [hj,avg_one]
  unfold maxSq
  simp only [he]
  rw [←Finset.prod_filter]
  simp

lemma pair_sq (p : Bias) (X Y : Kernel) :
    (avg p (pair X Y))^2 ≤ ms p X*ms p Y := by
  have hr : ReadTwo X Y (fun _ => 1) := fun _ => .inr (.inr (fun _ _ _ => rfl))
  have hh := triple_sq hr p
  have h0 : ms p (fun _ => 1)=1 := by simp [ms,avg_one]
  simp only [mul_one,h0] at hh
  exact hh

theorem refine_envelope (hf : Uses (internal S)ᶜ X) (h : Valid F)
    (hy : ∀ z, Y z ^ 2 ≤ (∏ j ∈ S, F j z)*c^2) (p : Bias) :
    avg p (pair X Y)^2 ≤ (∏ j ∈ S, avg p (F j))*(ms p X*c^2) := by
  let G := fun z => avg p (fun y => X y*Y (patch (internal S) y z))
  have hG : avg p G=avg p (pair X Y) := by
    rw [←patch_avg (internal S) p (pair X Y),avg_comm p (fun z y =>
      pair X Y (patch (internal S) z y))]
    have hh (z y : Roll) : X (patch (internal S) z y)=X z :=
      hf _ _ (fun d hd => by simp [patch,Finset.mem_compl.mp hd])
    simp only [G,pair,hh]
  have he (z : Roll) : G z ^ 2 ≤ (∏ j, wrap p S F j z)*(ms p X*c^2) := by
    have h0 := pair_sq p X (fun y => Y (patch (internal S) y z))
    have h1 := avg_mono p (fun y => hy (patch (internal S) y z))
    rw [avg_right,wrap_row h] at h1
    exact h0.trans ((mul_le_mul_of_nonneg_left h1 (ms_nn p X)).trans_eq (by ring))
  have hw := envelope (wrap_ok h p S) G (mul_nonneg (ms_nn _ _) (sq_nonneg _)) he p
  rwa [hG,wrap_max] at hw

def retainStar (t : Tab) (p : Bias) (S : Team) (i : Player) (b : Bool) (Y : Kernel) : Kernel :=
  fun z => avg p (fun y => Y y*raw t b S (swapIn i z y))

lemma star_control (ht : Admissible t) (hi : i∉S)
    (he : ∀ U ⊆ S, Petal.bill p i b U Y ^ 2 ≤ comparison q i b U*c^2) (z : Roll) :
    retainStar t p S i b Y z ^ 2 ≤ (∏ j ∈ S, outsideWeight t q i b j z)*c^2 := by
  rcases Soft.alternatives ht q b hi z with hh|⟨T,hT,hR,hQ⟩
  · have hz : retainStar t p S i b Y z=0 := by simp only [retainStar,hh,mul_zero,avg_const]
    rw [hz,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (Finset.prod_nonneg fun j _ => ((outside_valid t q i b).bound j z).1)
      (sq_nonneg _)
  rw [hQ]
  unfold retainStar
  simp only [hR]
  exact he T hT

lemma star_pair (p : Bias) (t : Tab) (S : Team) (b : Bool) (hx : Uses (star i)ᶜ X)
    (hy : Uses (star i) Y) :
    Soft.pay t p b S (pair X Y) = avg p (pair X (retainStar t p S i b Y)) := by
  rw [Soft.pay,←avg_swap i]
  have h1 (z u : Roll) : X (swapIn i z u)=X z :=
    hx _ _ (fun d hd => by
      have hn : i∉d.val := fun hh => (Finset.mem_compl.mp hd)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      simp [swapIn,hn])
  have h2 (z u : Roll) : Y (swapIn i z u)=Y u :=
    hy _ _ (fun d hd => by simp [swapIn,(Finset.mem_filter.mp hd).2])
  simp only [pair,h1,h2,mul_assoc,avg_left]
  rfl

theorem tilted_bound (ht : Admissible t) (hi : i∉S) (hc : S.card=4)
    (hu : Uses (internal S)ᶜ X) (hx : Uses (star i)ᶜ X) (hy : Uses (star i) Y)
    (hn : 0 ≤ c) (he : ∀ U ⊆ S, Petal.bill p i b U Y ^ 2 ≤ comparison q i b U*c^2) :
    Soft.pay t p b S (pair X Y) ≤ Real.sqrt (ms p X)*c*Soft.level t p q b S i ^ 2 := by
  have h0 := Real.sqrt_nonneg (ms p X)
  have hh := refine_envelope hu (outside_valid t q i b) (star_control ht hi he) p
  have hm := prod_four hc (fun j => avg_nonneg
    (fun z => ((outside_valid t q i b).bound j z).1) p)
  rw [star_pair p t S b hx hy]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg h0 hn) (sq_nonneg _))
  rw [mul_pow,mul_pow,Real.sq_sqrt (ms_nn _ _),mul_comm (ms p X*c^2)]
  exact hh.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg (ms_nn _ _) (sq_nonneg _)))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
