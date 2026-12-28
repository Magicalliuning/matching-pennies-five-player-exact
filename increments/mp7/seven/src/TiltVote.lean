import TiltWeights
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool} {D : ℝ}

def Quiet (t : Tab) (p : Bias) (i : Player) : Prop :=
  ∀ j ∈ nbrs i, cylinder t p i true {j} * cylinder t p i false {j} ≤ C

lemma Quiet.opp (h : Quiet t p i) (s : Bool) (hj : j ∈ nbrs i) :
    cylinder t p i (!s) {j} * cylinder t p i s {j} ≤ C := by
  cases s
  · exact h _ hj
  · rw [mul_comm]; exact h _ hj

lemma clash_of (h : Quiet t p i) (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (he : C < ratio t p i (!s) S * ratio t p i s T) :
    Clash (cylinder t p i (!s) S) (cylinder t p i s T)
      (comparison p i (!s) S) (comparison p i s T) := by
  have hd : Disjoint S T := by
    by_contra h'
    obtain ⟨j,hj,hj'⟩ := Finset.not_disjoint_iff.mp h'
    have ha := (ratio_le t p (!s) hS).trans
      (cyl_mono t p i (!s) (Finset.singleton_subset_iff.mpr hj))
    have hb := (ratio_le t p s hT).trans
      (cyl_mono t p i s (Finset.singleton_subset_iff.mpr hj'))
    exact not_lt.mpr ((mul_le_mul ha hb (ratio_nn _ _ _ hT) (cyl_nn _ _ _ _ _)).trans
      (h.opp s (hS hj))) he
  refine ⟨cyl_range _ _ _ hS,cyl_range _ _ _ hT,cmp_one _ _ hS,cmp_one _ _ hT,?_,?_⟩
  · cases s
    · exact cyl_sum t p hS hT hd
    · rw [add_comm,add_comm (comparison _ _ _ _),mul_comm]
      exact cyl_sum t p hT hS hd.symm
  · have ha := cyl_range t p (!s) hS
    have hb := cyl_range t p s hT
    have hn := mul_nonneg (ha.1.trans ha.2) (hb.1.trans hb.2)
    unfold ratio at he
    rw [div_mul_div_comm,←mul_pow] at he
    rcases hn.eq_or_lt with h0|h0
    · rw [← h0,div_zero] at he
      exact False.elim (not_lt.mpr cpos.le he)
    exact (lt_div_iff₀ h0).mp he

lemma singleton_total (t : Tab) (p : Bias) (i j : Player) (s : Bool) :
    prob (p (spoke i j)) s + cylinder t p i (!s) {j} =
      cylinder t p i s {j} + cylinder t p i (!s) ∅ := by
  unfold cylinder
  rw [← lamp_mass,← avg_add,← avg_add]
  congr 1
  funext z
  cases s <;> cases he : z (spoke i j) <;> simp [event,face,lamp,he]

lemma opposite_total (t : Tab) (p : Bias) (i : Player) (s : Bool)
    (T : Team) : cylinder t p i (!s) ∅ + cylinder t p i s T ≤ 1 := by
  apply le_trans (add_le_add le_rfl (cyl_mono t p i s (Finset.empty_subset _)))
  unfold cylinder
  rw [← avg_add,← avg_one p]
  apply avg_mono
  intro z
  cases s <;> simp [event,face]

lemma other_cap (h : Quiet t p i) (hT : T ⊆ nbrs i)
    (hD : D = ratio t p i s T) (hd : 0 < D) (hv : 9/16 < cylinder t p i s T) :
    LocalBound t p (shiftLaw t p i s D hd) i (!s) (C/D) := by
  refine ⟨div_nonneg cpos.le hd.le,fun S hS => ?_⟩
  let x := cylinder t p i (!s) S
  let y := cylinder t p i s T
  let a := comparison p i (!s) S
  let B := comparison p i s T
  let a' := comparison (shiftLaw t p i s D hd) i (!s) S
  have hpos (j : Player) (hj : j ∈ S) :
      prob (p (spoke i j)) (!s) ≤ prob (shiftLaw t p i s D hd (spoke i j)) (!s) := by
    rw [inv_prob,inv_prob,shifted _ _ _ _ (hS hj)]
    exact sub_le_sub_left (adj_range (cyl_nn _ _ _ _ _) (prob_range _ _) hd.le).2 _
  have ha : a ≤ a' := Finset.prod_le_prod (fun _ _ => (prob_range _ _).1) hpos
  change x^2 ≤ a'*(C/D)
  rw [← mul_div_assoc,le_div_iff₀ hd]
  by_contra! hg
  have h0 : C < ratio t p i (!s) S * ratio t p i s T := by
    rw [←hD]
    have ha0 : 0 < a := by
      have hr : x ∈ Set.Icc (0:ℝ) a := cyl_range t p (!s) hS
      rcases (hr.1.trans hr.2).eq_or_lt with h'|h'
      · have h1 := le_antisymm (hr.2.trans_eq h'.symm) hr.1
        rw [h1,zero_pow (by decide : 2 ≠ 0),zero_mul] at hg
        exact False.elim (not_lt.mpr (mul_nonneg (h'.trans_le ha) cpos.le) hg)
      exact h'
    change C < x^2/a*D
    rw [div_mul_eq_mul_div,lt_div_iff₀ ha0]
    linarith only [hg,mul_le_mul_of_nonneg_right ha cpos.le]
  have hc : Clash x y a B := clash_of h hS hT h0
  have hxy : x ≤ y := by change 9/16 < y at hv;linarith only [hc.union,hv]
  obtain ⟨h1,h2,hgap⟩ := hc.bounds hxy
  have hx0 : 0 < x := by linarith
  have hD' : D ≤ (1-x)^2 := by
    have hb : 0 < B := (by change 9/16 < y at hv;linarith only [hc.hy.2,hv])
    change D = y^2/B at hD
    rw [hD,div_le_iff₀ hb]
    exact hc.neg_bound hxy
  let u := D*x/C
  have he : u*C = D*x := div_mul_cancel₀ _ cpos.ne'
  have hu : 1 < u := by
    apply lt_of_mul_lt_mul_right _ (mul_nonneg hx0.le cpos.le)
    have hx : x ≤ a' := hc.hx.2.trans ha
    linarith only [hg,mul_le_mul_of_nonneg_right hx cpos.le,congrArg (fun z => z*x) he]
  have hgn : 0 ≤ growth u := mul_nonneg (by norm_num)
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hu.le))
  have hh (j) (hj : j ∈ S) :
      prob (p (spoke i j)) (!s) * (1+growth u*F (prob (p (spoke i j)) (!s))) ≤
      prob (shiftLaw t p i s D hd (spoke i j)) (!s) := by
    rw [inv_prob,inv_prob,shifted _ _ _ _ (hS hj)]
    have hl : x ≤ cylinder t p i (!s) {j} :=
      cyl_mono t p i (!s) (Finset.singleton_subset_iff.mpr hj)
    have hm : cylinder t p i s {j} ≤ prob (p (spoke i j)) s := by
      have hv := (cyl_range t p s (Finset.singleton_subset_iff.mpr (hS hj))).2
      simpa [comparison] using hv
    have hy : cylinder t p i (!s) ∅ + y ≤ 1 := opposite_total t p i s T
    exact adj_lift h1 h2 hd hD' hu he (prob_range _ _).1 (prob_range _ _).2 hm
      ((mul_le_mul_of_nonneg_right hl (cyl_nn _ _ _ _ _)).trans (h.opp s (hS hj)))
      (by linarith only [hy,hgap,hl,singleton_total t p i j s])
  have hq : a*(1+growth u*F a) ≤ a' :=
    gain_prod S (fun j => prob (p (spoke i j)) (!s))
      (fun j => prob (shiftLaw t p i s D hd (spoke i j)) (!s))
      hgn (fun _ _ => prob_range _ _) hh
  have hb := (amplify h1.le h2.le hc.hx.2 hc.ha hu.le
    (he.le.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left hD' hx0.le))).trans hq
  linarith only [hg,mul_le_mul_of_nonneg_right hb cpos.le,congrArg (fun z => z*x) he]

lemma tilt_top (ht : Admissible t) (h : Quiet t p i) (hT : T ⊆ nbrs i)
    (hD : LocalBound t p p i s (ratio t p i s T)) (hv : 9/16 < cylinder t p i s T) :
    (productScore p t)^2 ≤ 9/16 := by
  have h0 : 0 < ratio t p i s T := by
    have hh := (cyl_range t p s hT).2
    exact div_pos (sq_pos_of_pos (by linarith : 0 < cylinder t p i s T)) (by linarith)
  have h1 : ratio t p i s T ≤ 1 := (ratio_le t p s hT).trans
    ((cyl_range t p s hT).2.trans (cmp_one p s hT))
  have ha := other_cap h hT rfl h0 hv
  have hb := protect t p i s h0 h1 hD
  have hh : 4096 * (headPoly p t * tailPoly p t)^2 ≤ (C/ratio t p i s T)*ratio t p i s T := by
    cases s
    · exact local_product ht ha hb
    · rw [mul_comm (C/_)]
      exact local_product ht hb ha
  rw [div_mul_cancel₀ _ h0.ne'] at hh
  unfold productScore
  unfold C at hh
  linarith only [hh]

theorem forced_pair (ht : Admissible t) (h : 9/16 < (productScore p t)^2) (i : Player) :
    ∃ j ∈ nbrs i, C < cylinder t p i true {j} * cylinder t p i false {j} := by
  by_contra! hq
  obtain ⟨S,hS,h1⟩ := maxima t p i true
  obtain ⟨T,hT,h2⟩ := maxima t p i false
  have he : C < ratio t p i true S * ratio t p i false T := by
    unfold productScore at h
    unfold C
    linarith only [local_product ht h1 h2,h]
  rcases le_total (cylinder t p i true S) (cylinder t p i false T) with hm|hm
  · have hl := (clash_of (s:=false) hq hS hT he).big hm
    exact not_lt.mpr (tilt_top ht hq hT h2 hl) h
  · rw [mul_comm] at he
    have hl := (clash_of (s:=true) hq hT hS he).big hm
    exact not_lt.mpr (tilt_top ht hq hS h1 hl) h

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
