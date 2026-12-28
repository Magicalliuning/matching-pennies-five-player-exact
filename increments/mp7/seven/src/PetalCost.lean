import PetalDrop
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {S : Team} {x y a u r z P D : ℝ}
def rad (z : ℝ) := z+z^2+z^3+z^4
def fee (x z : ℝ) := (1-x)*(1-z^4)+x*rad z
lemma rad_nn (hz : 0 ≤ z) : 0 ≤ rad z := by unfold rad;positivity

lemma fourth {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, z^4=x := by
  let a := Real.sqrt x
  let b := Real.sqrt a
  have he : b^4=x := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact (congrArg (fun r : ℝ => r^2) (Real.sq_sqrt (Real.sqrt_nonneg x))).trans (Real.sq_sqrt hx.1)
  refine ⟨b,⟨Real.sqrt_nonneg _,?_⟩,he⟩
  by_contra! h
  exact (show (1:ℝ)<b^4 by simpa using pow_lt_pow_left₀ h zero_le_one (by decide : (4:ℕ)≠0)).not_ge
    (he.trans_le hx.2)

lemma gap_root (hx : 0 < x) (hu : u ∈ Set.Icc (0:ℝ) x) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, u=x*(1-z^4) := by
  obtain ⟨z,hz,he⟩ := fourth (show 1-u/x ∈ Set.Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr ((div_le_one hx).mpr hu.2),sub_le_self _ (div_nonneg hu.1 hx.le)⟩)
  exact ⟨z,hz,by rw [he,sub_sub_cancel,mul_div_cancel₀ _ hx.ne']⟩

lemma rad_gap (ha : a ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (h0 : 0 ≤ D) (h1 : x*(a^4-z^4) ≤ D) :
    x*(1-z^4)*a^4-D ≤ x*rad z*(a^3-a^4) := by
  have ha0 := ha.1
  have hz0 := hz.1
  unfold rad
  rcases le_total a z with h|h
  · have hp := mul_nonneg (mul_nonneg hx (pow_nonneg ha0 3))
      (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+z+z^2+z^3 by positivity))
    linarith only [hp,h0]
  · have hg : 0 ≤ a^2*(1+z+z^2)+a*z*(1+z)+z^2 := by positivity
    have hp := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr ha.2))
      (mul_nonneg (mul_nonneg hz0 (sub_nonneg.mpr h)) hg)
    linarith only [hp,h1]

def removed (S : Team) (v : Player → ℝ) (j : Player) := ∏ k ∈ S.erase j, v k

lemma product_remove (hc : S.card=4) (v : Player → ℝ) :
    ∏ j ∈ S, removed S v j = (∏ j ∈ S, v j)^3 := by
  have he (j : Player) : removed S v j = ∏ k ∈ S, if k=j then 1 else v k := by
    unfold removed
    have eq : S.erase j = S.filter (fun k => k≠j) := by ext; simp [and_comm]
    rw [eq,Finset.prod_filter]
    simp [ite_not]
  simp only [he]
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j hj
  rw [←Finset.mul_prod_erase _ _ hj,if_pos rfl,one_mul]
  have heq : (∏ i ∈ S.erase j, if j=i then (1:ℝ) else v j) =
      ∏ _i ∈ S.erase j, v j :=
    Finset.prod_congr rfl (fun _ h => if_neg (Finset.mem_erase.mp h).1.symm)
  rw [heq,Finset.prod_const,Finset.card_erase_of_mem hj,hc]

lemma removed_lower (hc : S.card=4) {v : Player → ℝ} (hv : ∀ j ∈ S, 0 ≤ v j)
    (he : (∏ j ∈ S, v j)=a^4) :
    4*a^3 ≤ ∑ j ∈ S, removed S v j := by
  have hn (j : Player) : 0 ≤ removed S v j :=
    Finset.prod_nonneg fun i hi => hv _ (Finset.mem_erase.mp hi).2
  have hp := prod_four hc hn
  rw [product_remove hc,he,←pow_mul,←pow_mul] at hp
  have hl : 0 ≤ (∑ j ∈ S, removed S v j)/4 :=
    div_nonneg (Finset.sum_nonneg fun j _ => hn j) (by norm_num)
  have hh : (a^3)^4 ≤ ((∑ j ∈ S, removed S v j)/4)^4 := by rw [←pow_mul];exact hp
  have h1 : a^3 ≤ (∑ j ∈ S, removed S v j)/4 := by
    by_contra! he
    exact hh.not_gt (pow_lt_pow_left₀ he hl (by decide))
  linarith only [h1]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
