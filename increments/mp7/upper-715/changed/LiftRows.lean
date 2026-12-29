import LiftLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Tilt
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool} {D : ℝ} {v : Player → ℝ}

lemma Low.sep (h : Low t p i) (ht : Admissible t)
    (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (he : cap < ratio t p i (!s) S * ratio t p i s T) :
    Sep (cylinder t p i (!s) S) (cylinder t p i s T)
        (comparison p i (!s) S) (comparison p i s T) := by
  have hd := h.disjoint ht s hS hT (cap_eighth.trans he)
  refine ⟨cyl_range _ _ _ hS,cyl_range _ _ _ hT,cmp_one _ _ hS,cmp_one _ _ hT,?_,?_⟩
  · cases s
    · exact cyl_sum t p hS hT hd
    · rw [add_comm,add_comm (comparison _ _ _ _),mul_comm]
      exact cyl_sum t p hT hS hd.symm
  · have ha := cyl_range t p (!s) hS
    have hb := cyl_range t p s hT
    have hn := mul_nonneg (ha.1.trans ha.2) (hb.1.trans hb.2)
    unfold ratio at he
    rw [div_mul_div_comm,← mul_pow] at he
    rcases hn.eq_or_lt with h0|h0
    · rw [←h0,div_zero] at he
      exact False.elim (not_lt.mpr cap_pos.le he)
    exact (lt_div_iff₀ h0).mp he

lemma Peak.gap (hp : Peak t p i s v) (hS : S ⊆ nbrs i) (hj : j ∈ S) (T : Team) :
    prob (p (spoke i j)) s ≤ v j + 2*(1-cylinder t p i (!s) S-cylinder t p i s T) := by
  let q := prob (p (spoke i j)) s
  let r := cylinder t p i s {j}
  have hsj : ({j} : Team) ⊆ nbrs i := Finset.singleton_subset_iff.mpr (hS hj)
  have hv : r^2 ≤ q*v j := by
    have he : comparison p i s {j}=q := by simp [comparison,q]
    unfold r
    rw [←ratio_exact t p s hsj,he]
    exact mul_le_mul_of_nonneg_left (hp.top _ hsj _ (by simp)) (prob_nonneg _ _)
  have hr : 2*r-q ≤ v j := by
    rcases (show 0 ≤ q from prob_nonneg _ _).eq_or_lt with h|h
    · have h1 : r ≤ q := by simpa [comparison,q,r] using (cyl_range t p s hsj).2
      linarith only [h,h1,hp.nn j]
    apply le_of_mul_le_mul_left _ h
    linarith only [hv,sq_nonneg (q-r)]
  unfold q r at hr
  linarith only [hr,singleton_total t p i j s,opposite_total t p i s T,
    cyl_mono t p i (!s) (Finset.singleton_subset_iff.mpr hj)]

lemma Peak.cross (hp : Peak t p i s v) (ht : Admissible t) (h : Low t p i)
    (hS : S ⊆ nbrs i) (hj : j ∈ S) :
    ratio t p i (!s) S * v j ≤ 1/8 := by
  obtain ⟨U,hU,hu,he⟩ := hp.hit j (hS hj)
  rw [he]
  by_contra! hh
  exact Finset.disjoint_left.mp (h.disjoint ht s hS hU hh) hj hu

lemma Peak.free_cap (hp : Peak t p i s v) (hj : j∈nbrs i) :
    v j≤prob (p (spoke i j)) s := by
  obtain ⟨U,hU,hu,he⟩ := hp.hit j hj
  rw [he]
  exact (ratio_le t p s hU).trans ((cyl_range t p s hU).2.trans (cmp_leg p s hU hu))

lemma Low.mass_bound (h : Low t p i) (hS : S⊆nbrs i) (hj : j∈S) (s : Bool) (T : Team) :
    cylinder t p i (!s) S ≤ 1/8+(1-prob (p (spoke i j)) s)*(1-cylinder t p i s T) := by
  have hc : cylinder t p i (!s) {j} =
      impact p t i j+(1-prob (p (spoke i j)) s)*cylinder t p i (!s) ∅ := by
    have he := singleton_total t p i j s
    rw [single_cylinder,single_cylinder] at he
    rw [single_cylinder]
    cases s <;> simp only [impact,prob,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at he ⊢ <;>
      linarith only [he,congrArg (fun x => (p (spoke i j):ℝ)*x) he]
  have hy := opposite_total t p i s T
  have hv := cyl_mono t p i (!s) (Finset.singleton_subset_iff.mpr hj)
  linarith only [hv,hc,h j (hS hj),mul_le_mul_of_nonneg_left hy
    (sub_nonneg.mpr (prob_range (p (spoke i j)) s).2)]

lemma small_leg {q v D L : ℝ} (hl : L≤1/2) (hD : 0<D) (hd : D≤1)
    (hu : cap<L*D) (h0 : L*D≤4/27) (hq : 0≤q) (h : q≤2/11) (hv : v≤q) :
    (1-q)*(1+discount (L*D)*F (1-q)) ≤ 1-adj D v q := by
  have he := cap_eighth.trans hu
  have hp := cap_pos.trans hu
  have h1 : 1/4 ≤ D := by linarith only [he,mul_le_mul_of_nonneg_right hl hD.le]
  have h2 : D ≤ Real.sqrt D := Real.le_sqrt_of_sq_le
    (by linarith only [mul_le_of_le_one_right hD.le hd])
  have h3 : adj D v q ≤ q*(3/4) := by
    unfold adj
    apply mul_le_mul_of_nonneg_left _ hq
    apply (min_le_right _ _).trans
    apply max_le
    · rw [div_le_iff₀ hD];linarith only [h,h1,hv]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hD)]
    linarith only [h,h1,h2]
  have h4 : discount (L*D)≤1/4 := by
    have h5 : 27/32≤(1/8)/(L*D) := (le_div_iff₀ hp).mpr (by linarith only [h0])
    unfold discount;linarith only [h5]
  have h6 : 0≤discount (L*D) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hp).mpr he.le))
  have h7 := F_simple (x:=1-q) ⟨by linarith only [h],sub_le_self _ hq⟩
  linarith only [mul_le_mul_of_nonneg_left h7 h6,mul_le_mul_of_nonneg_right h4 hq,h3]

lemma leg_lift {q v D L x y a b : ℝ} (hs : Sep x y a b) (hl : x ≤ y)
    (hL : L ∈ Set.Icc (0:ℝ) x) (hD : 0 < D) (hd : D ≤ (1-x)^2)
    (hu : cap < L*D) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hc : L*v ≤ 1/8) (hg : x≤1/8+(1-q)*(1-y)) (hv : v≤q) :
    (1-q)*(1+discount (L*D) * F (1-q)) ≤ 1-adj D v q := by
  have he : 0 < L*D := cap_pos.trans hu
  have h1 := Real.sqrt_pos.mpr hD
  have h2 : Real.sqrt D ≤ 1-x := Real.sqrt_le_iff.mpr
    ⟨sub_nonneg.mpr (hs.hx.2.trans hs.ha),hd⟩
  have hr : L*Real.sqrt D*q ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hL.2 h2 h1.le hs.hx.1) hq.1).trans
      (hs.leg_cost hl hq hg)
  rcases le_or_gt q (2/11) with h|h
  · have hU : D≤1 := hd.trans (pow_le_one₀ (sub_nonneg.mpr (hs.hx.2.trans hs.ha))
      (sub_le_self _ hs.hx.1))
    have h0 : L*D≤4/27 :=
      (mul_le_mul hL.2 hd hD.le hs.hx.1).trans
        (by linarith only [mul_nonneg (sq_nonneg (3*x-1)) (show 0≤4-3*x by linarith only [hs.small hl])])
    exact small_leg (hL.2.trans (hs.small hl).le) hD hU hu h0 hq.1 h hv
  have h3 : v/D ≤ (1/8)/(L*D) := by
    rw [div_le_div_iff₀ hD he]
    linarith only [mul_le_mul_of_nonneg_right hc hD.le]
  have h4 : q/Real.sqrt D ≤ (1/8)/(L*D) := by
    rw [div_le_div_iff₀ h1 he]
    linarith only [mul_le_mul_of_nonneg_right hr h1.le,
      congrArg (fun z => q*L*z) (Real.sq_sqrt hD.le)]
  have h5 : min 1 (max (v/D) (q/Real.sqrt D)) ≤ (1/8)/(L*D) :=
    (min_le_right _ _).trans (max_le h3 h4)
  have h6 := F_frac (x:=1-q) ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩
  have h7 : 0 ≤ 1-(1/8)/(L*D) :=
    sub_nonneg.mpr ((div_le_one he).mpr (cap_eighth.trans hu).le)
  have h8 : 11/10*((1-q)*F (1-q))≤q := by
    linarith only [h6,mul_le_mul_of_nonneg_left h.le hq.1]
  unfold adj discount
  linarith only [mul_le_mul_of_nonneg_left h8 h7,mul_le_mul_of_nonneg_left h5 hq.1]

lemma Peak.lift (hp : Peak t p i s v) (ht : Admissible t) (h : Low t p i)
    (hT : T ⊆ nbrs i) (hD : D = ratio t p i s T)
    (hd : 0 < D) (hv : 4*cap < cylinder t p i s T) :
    LocalBound t p (hp.law hd) i (!s) (cap/D) := by
  refine ⟨div_nonneg cap_pos.le hd.le,fun S hS => ?_⟩
  let x := cylinder t p i (!s) S
  let y := cylinder t p i s T
  let a := comparison p i (!s) S
  let a' := comparison (hp.law hd) i (!s) S
  let L := ratio t p i (!s) S
  have hL : a*L=x^2 := ratio_exact t p _ hS
  have hn : 0 ≤ a := (cyl_range t p (!s) hS).1.trans (cyl_range t p (!s) hS).2
  have hq : a ≤ a' := by
    apply Finset.prod_le_prod (fun _ _ => (prob_range _ _).1)
    intro j hj
    rw [inv_prob,inv_prob,hp.at_leg _ (hS hj)]
    exact sub_le_sub_left (adj_range (hp.nn _) (prob_range _ _) hd.le).2 _
  change x^2 ≤ a'*(cap/D)
  rw [←mul_div_assoc,le_div_iff₀ hd,←hL,mul_assoc]
  rcases le_or_gt (L*D) cap with hh|hh
  · exact (mul_le_mul_of_nonneg_left hh hn).trans (mul_le_mul_of_nonneg_right hq cap_pos.le)
  have hs := h.sep ht hS hT (s:=s) (by rw [←hD];exact hh)
  have hl : x ≤ y := by
    change 4*cap < y at hv
    have he : x+y ≤ 1 := hs.union
    linarith only [he,cap_eighth,hv]
  have he : comparison p i s T * D = y^2 := by rw [hD];exact ratio_exact _ _ _ hT
  have hd' : D ≤ (1-x)^2 := by
    have hb := (lt_trans (show 0 < 4*cap by norm_num [cap]) hv).trans_le hs.hy.2
    apply le_of_mul_le_mul_left _ hb
    linarith only [hs.neg_bound hl,he]
  have hg : 0 ≤ discount (L*D) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one (cap_pos.trans hh)).mpr (cap_eighth.trans hh).le))
  have hgrow : a*(1+discount (L*D)*F a) ≤ a' := by
    apply gain_prod S (fun j => prob (p (spoke i j)) (!s))
      (fun j => prob (hp.law hd (spoke i j)) (!s)) hg (fun _ _ => prob_range _ _)
    intro j hj
    rw [inv_prob,inv_prob,hp.at_leg _ (hS hj)]
    exact leg_lift hs hl ⟨ratio_nn _ _ _ hS,ratio_le _ _ _ hS⟩ hd hd' hh
      (prob_range _ _) (hp.cross ht h hS hj) (h.mass_bound hS hj s T) (hp.free_cap (hS hj))
  have hres := hs.gain hl hL he hh
  exact (mul_le_mul_of_nonneg_left hres hn).trans (by
    linarith only [mul_le_mul_of_nonneg_right hgrow cap_pos.le])

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
