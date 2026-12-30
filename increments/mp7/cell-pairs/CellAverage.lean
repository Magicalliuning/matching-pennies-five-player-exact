import BundleMerge
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
open BinaryReduction.Rigidity (prob)
noncomputable section
namespace Cell
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pin (p : Bias ι) (i : ι) (b : Bool) := Function.update p i (if b then 1 else 0)

lemma avg_split (p : Bias ι) (d : ι) (g : Roll ι → ℝ) :
    avg p g = (1-(p d : ℝ))*avg (pin p d false) g + (p d : ℝ)*avg (pin p d true) g := by
  unfold avg
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  let R := ∏ e ∈ Finset.univ.erase d, prob (p e) (z e)
  have fac (q : Bias ι) (hq : ∀ e, e ≠ d → q e = p e) :
      mass q z = prob (q d) (z d) * R := by
    rw [mass,← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
    congr 1
    exact Finset.prod_congr rfl fun e he => by rw [hq e (Finset.mem_erase.mp he).1]
  rw [fac p (fun _ _ => rfl),fac (pin p d false) (by intro e he; simp [pin,he]),
    fac (pin p d true) (by intro e he; simp [pin,he])]
  cases h : z d <;> simp [pin,prob] <;> ring

lemma fixed (q : Bias ι) (d : ι) (b : Bool) (F : Kernel ι) :
    avg (pin q d b) F=avg q (fun z => F (Function.update z d b)) := by
  have he (c : Bool) : avg (pin q d c) (fun z => F (Function.update z d b)) =
      avg (pin q d b) F := by
    let G := fun z => F (Function.update z d b)
    have h (v : Bool) : avg (pin q d v) G = avg q G := by
      unfold avg
      let A := Finset.univ.erase d
      let rest (z : Roll ι) := (∏ e∈A,prob (q e) (z e))*G z
      have fac (u : Bias ι) (hu : ∀ e, e≠d → u e=q e) (z : Roll ι) :
          mass u z * G z=prob (u d) (z d)*rest z := by
        unfold mass rest
        rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ d),mul_assoc]
        have ht : (∏ e∈A,prob (u e) (z e))=∏ e∈A,prob (q e) (z e) :=
          Finset.prod_congr rfl fun e he => by rw [hu _ (Finset.mem_erase.mp he).1]
        rw [ht]
      have u : ∀ e, e≠d → pin q d v e=q e := fun e h => Function.update_of_ne h _ _
      simp_rw [fac (pin q d v) u,fac q (fun _ _ => rfl)]
      let sw : Equiv.Perm (Roll ι) :=
        { toFun := fun z => Function.update z d (!z d)
          invFun := fun z => Function.update z d (!z d)
          left_inv := fun z => by simp
          right_inv := fun z => by simp }
      have hr (z : Roll ι) : rest (sw z)=rest z := by
        have hv : G (sw z)=G z := by simp [G,sw]
        unfold rest
        rw [hv]
        congr 1
        apply Finset.prod_congr rfl
        intro e he
        simp [sw,Function.update_of_ne (Finset.mem_erase.mp he).1]
      have H (x : I) : 2*(∑ z : Roll ι, prob x (z d)*rest z)=∑ z, rest z := by
        rw [two_mul]
        conv_lhs => rhs;rw [←Equiv.sum_comp sw]
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [hr]
        have hu : sw z d=(!z d) := Function.update_self _ _ _
        rw [hu,←add_mul]
        cases z d <;> simp [prob]
      linarith only [H (pin q d v d),H (q d)]
    rw [show avg (pin q d c) (fun z => F (Function.update z d b))=avg (pin q d b) G from
      (h c).trans (h b).symm]
    apply Finset.sum_congr rfl
    intro x _
    rcases (mass_good (pin q d b) x).eq_or_lt with hs|hs
    · rw [←hs,zero_mul,zero_mul]
    have hval : 0<prob (pin q d b d) (x d) := by
      refine lt_of_le_of_ne (BinaryReduction.Rigidity.prob_nonneg _ _) ?_
      intro h0
      exact hs.ne' (Finset.prod_eq_zero (Finset.mem_univ d) h0.symm)
    have hb : x d=b := by
      cases b <;> cases h0 : x d <;> simp [h0,pin,prob] at hval ⊢
    simp [G,←hb]
  have hh := avg_split q d (fun z => F (Function.update z d b))
  change avg q _ = (1-(q d:ℝ))*avg (pin q d false) _ + (q d:ℝ)*avg (pin q d true) _ at hh
  rw [he false,he true] at hh
  linarith only [hh]

lemma refresh (q : Bias ι) (d : ι) (a : I) (F : Kernel ι) :
    avg (Function.update q d a) F =
      (a:ℝ)*avg q (fun z => F (Function.update z d true))+
      (1-(a:ℝ))*avg q (fun z => F (Function.update z d false)) := by
  rw [←fixed,←fixed,add_comm]
  have h := avg_split (Function.update q d a) d F
  simp only [pin,Function.update_idem,Function.update_self] at h
  exact h

end Cell
end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
