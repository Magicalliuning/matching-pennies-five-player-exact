import TwoPatterns
namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles
open BinaryReduction (I)
open BinaryReduction.Rigidity (pin support mem_live live prob)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {p : Bias ι} {q : Bias (Die n)} {d : Die n}

lemma interchange {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Bias ι) (q : Bias κ) (F : Roll ι → Roll κ → ℝ) :
    avg p (fun x => avg q (F x))=avg q (fun y => avg p (fun x => F x y)) := by
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

lemma fixed (q : Bias (Die n)) (d : Die n) (b : Bool) (F : Kernel (Die n)) :
    avg (pin q d b) F=avg q (fun z => F (Function.update z d b)) := by
  have he (c : Bool) : avg (pin q d c) (fun z => F (Function.update z d b)) =
      avg (pin q d b) F := by
    let G := fun z => F (Function.update z d b)
    have h (v : Bool) : avg (pin q d v) G = avg q G := by
      unfold avg
      let A := Finset.univ.erase d
      let rest (z : Roll (Die n)) := (∏ e∈A,prob (q e) (z e))*G z
      have fac (u : Bias (Die n)) (hu : ∀ e, e≠d → u e=q e) (z : Roll (Die n)) :
          mass u z * G z=prob (u d) (z d)*rest z := by
        unfold mass rest
        rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ d),mul_assoc]
        have ht : (∏ e∈A,prob (u e) (z e))=∏ e∈A,prob (q e) (z e) :=
          Finset.prod_congr rfl fun e he => by rw [hu _ (Finset.mem_erase.mp he).1]
        rw [ht]
      have u : ∀ e, e≠d → pin q d v e=q e := fun e h => Function.update_of_ne h _ _
      simp_rw [fac (pin q d v) u,fac q (fun _ _ => rfl)]
      let sw : Equiv.Perm (Roll (Die n)) :=
        { toFun := fun z => Function.update z d (!z d)
          invFun := fun z => Function.update z d (!z d)
          left_inv := fun z => by simp
          right_inv := fun z => by simp }
      have hr (z : Roll (Die n)) : rest (sw z)=rest z := by
        have hv : G (sw z)=G z := by simp [G,sw]
        unfold rest
        rw [hv]
        congr 1
        apply Finset.prod_congr rfl
        intro e he
        simp [sw,Function.update_of_ne (Finset.mem_erase.mp he).1]
      have H (x : I) : 2*(∑ z : Roll (Die n), prob x (z d)*rest z)=∑ z, rest z := by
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
    have hval : 0<prob (pin q d b d) (x d) := support.mp hs d
    have hb : x d=b := by
      cases b <;> cases h0 : x d <;> simp [h0,pin,prob] at hval ⊢
    simp [G,←hb]
  have hh := BinaryReduction.Rigidity.avg_split q d (fun z => F (Function.update z d b))
  change avg q _ = (1-(q d:ℝ))*avg (pin q d false) _ + (q d:ℝ)*avg (pin q d true) _ at hh
  rw [he false,he true] at hh
  linarith only [hh]

lemma refresh (q : Bias (Die n)) (d : Die n) (a : I) (F : Kernel (Die n)) :
    avg (Function.update q d a) F =
      (a:ℝ)*avg q (fun z => F (Function.update z d true))+
      (1-(a:ℝ))*avg q (fun z => F (Function.update z d false)) := by
  rw [←fixed,←fixed,add_comm]
  have h := BinaryReduction.Rigidity.avg_split (Function.update q d a) d F
  simp only [pin,Function.update_idem,Function.update_self] at h
  exact h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Bundles
