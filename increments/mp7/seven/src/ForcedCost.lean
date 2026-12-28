import ArmCut

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {d : Axis}

lemma side_inv (w : ℝ) (b : Bool) : side w (!b)=1-side w b := by
  cases b <;> simp [side]

lemma Least.side_bound (h : Least p t (value 7) w) (d : Axis) (b : Bool) :
    side w b * avg p (raw t b d.valᶜ) ≤ value 7 := by
  let r : I := if b then 1 else 0
  let q : Bias := Function.update p d r
  have ho : Outside d t (copyAt t d) := by
    intro i hi
    funext z
    simp [copyAt,hi]
  have hu : dual (copyAt t d) w q ≤ value 7 :=
    h.pair_any ho (fun _ hh => Function.update_of_ne hh _ _)
  change linear (winMass (copyAt t d) true q) (winMass (copyAt t d) false q) w ≤ _ at hu
  unfold q at hu
  rw [copy_pay,copy_pay] at hu
  cases b <;> simpa [side,linear,r,prob] using hu

lemma Forces.off (hd : Forces t p d b) (hl : d ∈ live p) :
    winMass t b (pin p d (!b)) = 0 := by
  by_contra hn
  obtain ⟨z,hz,hw⟩ := avg_pos (lt_of_le_of_ne (win_nonneg _ _ _) (Ne.symm hn))
  have he := hd z ⟨pin_unmass hl hz,hw⟩
  have hu := he.symm.trans (support_pin_eq hz)
  cases b <;> contradiction

theorem Forces.cost (hd : Forces t p d b) (hl : d ∈ live p)
    (h : Least p t (value 7) w) :
    (1-side w b) * avg p (raw t (!b) d.valᶜ) = value 7 := by
  have hv := h.side_bound d (!b)
  rw [side_inv] at hv
  refine le_antisymm hv ?_
  have hh : value 7 = (1-side w b)*winMass t (!b) (pin p d (!b)) := by
    have hu := h.axis d hl (!b)
    have he := hd.off hl
    change linear (winMass t true _) (winMass t false _) w = _ at hu
    cases b
    · change winMass t false (pin p d true)=0 at he
      change linear (winMass t true (pin p d true)) (winMass t false (pin p d true)) w = _ at hu
      simp only [linear,he,mul_zero,add_zero] at hu
      simpa [side] using hu.symm
    · change winMass t true (pin p d false)=0 at he
      change linear (winMass t true (pin p d false)) (winMass t false (pin p d false)) w = _ at hu
      simp only [linear,he,mul_zero,zero_add] at hu
      exact hu.symm
  rw [hh,←side_inv]
  exact mul_le_mul_of_nonneg_left
    ((avg_mono _ (win_le_raw t (!b) d.valᶜ)).trans_eq
      (pin_relabel _ _ _ _ (raw_ignores t d (!b)))) (side_pos h.weight _).le

lemma Forces.bias (hd : Forces t p d b) (hl : d ∈ live p)
    (h : Least p t (value 7) w) : side w b ≤ prob (p d) b := by
  have hs : winMass t b p = value 7 := by cases b;exact h.balancedT;exact h.balancedH
  have hu : value 7 ≤ prob (p d) b * avg p (raw t b d.valᶜ) := by
    rw [←hs]
    have hg : Gate t p b d.val (lamp d b) :=
      ⟨(lamp_uses d b).weaken (Finset.singleton_subset_iff.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _⟩)),
        fun _ => (lamp_range _ _ _).1,fun z hz hw => by simp [lamp,hd z ⟨hz,hw⟩]⟩
    simpa only [lamp_mass] using hg.first
  have h0 : 0 < avg p (raw t b d.valᶜ) := by
    by_contra! hn
    exact not_le.mpr (lt_trans (by norm_num [Vlo]) lower_numeric) (hu.trans
      (mul_nonpos_of_nonneg_of_nonpos (prob_live hl b).1.le hn))
  exact le_of_mul_le_mul_right ((h.side_bound d b).trans hu) h0

namespace Arms
variable (s : Arms)
lemma rejoin (ht : Admissible t) (b : Bool)
    (hx : prob (p s.d) b ≤ prob (p s.f) b) :
    avg p (raw t (!b) s.e.valᶜ) ≤
    linear (s.meanCol t p (!b) b b) (s.meanCol t p (!b) (!b) (!b)) (prob (p s.d) b) := by
  have he := s.mask t p b (!b) (fun _ _ _ => 1)
  have hd : dye b true=b := by cases b <;> rfl
  have hf : dye b false=(!b) := by cases b <;> rfl
  simp only [one_mul,hd,hf,law3,bern] at he
  have hu := mul_nonneg (prob_nonneg (p s.d) b) (sub_nonneg.mpr (prob_range (p s.f) b).2)
  have hv := mul_le_mul_of_nonneg_left (s.super_col ht p (!b) b) hu
  have hw := mul_le_mul_of_nonneg_left (s.mean_top ht p (!b) (!b) b) (sub_nonneg.mpr hx)
  unfold linear
  linarith only [he,hv,hw]

theorem force_cost (h : Least p t (value 7) w) (hl : s.e ∈ live p)
    (hn : ∀ z, Wins t p b z → s.need b z)
    (hx : prob (p s.d) b ≤ prob (p s.f) b) :
    side w b ≤ prob (p s.e) b * prob (p s.f) b := by
  have hm : Forces t p s.e b := fun z hz => (hn z hz).2.1
  have hg := hm.cost hl h
  have hp : 0 < avg p (raw t (!b) s.e.valᶜ) := by
    have hh : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
    by_contra! hu
    rw [←side_inv] at hg
    exact hh.not_ge (hg.ge.trans (mul_nonpos_of_nonneg_of_nonpos (side_pos h.weight _).le hu))
  have hr := mul_le_mul_of_nonneg_left (s.rejoin h.admissible b hx)
    (sub_nonneg.mpr (mul_le_one₀ (prob_range (p s.e) b).2 (prob_nonneg (p s.f) b)
      (prob_range (p s.f) b).2))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hr,s.swap_bound h hn,hg]

end Arms
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
