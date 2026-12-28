import Overlap
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
namespace Overlap
variable {t : Tab} {p : Bias} {i j : Player} {S T : Team}

lemma slope {a x r b q : ℝ} (hr : 0 ≤ r) (hrx : r ≤ x) (hxa : x ≤ a)
    (he : a*r=x^2) (hb : 0 ≤ b) (hs : a*q ≤ 2*(r*b)) :
    q*(a-x) ≤ (a-r)*b := by
  rcases (hr.trans (hrx.trans hxa)).eq_or_lt with ha|ha
  · have hu : a=x := by linarith
    have hv : a=r := by linarith
    linarith only [congrArg (fun u => q*u) hu,congrArg (fun u => u*b) hv]
  have hh : a*q ≤ (a+x)*b :=
    hs.trans (by linarith only [mul_le_mul_of_nonneg_right (add_le_add (hrx.trans hxa) hrx) hb])
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hxa),
    congrArg (fun u => u*b) he]

lemma cmp_leg (p : Bias) (s : Bool) (hS : S ⊆ nbrs i) (hs : j ∈ S) :
    comparison p i s S ≤ prob (p (spoke i j)) s := by
  rw [leg_mass p i s hs]
  exact mul_le_of_le_one_right (prob_nonneg _ _) (cmp_one p s ((Finset.erase_subset _ _).trans hS))

lemma both_small (p : Bias) (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (hs : j ∈ S) (hu : j ∈ T) (hd : ¬Disjoint (S.erase j) (T.erase j)) :
    comparison p i true S * comparison p i false T ≤ 1/16 := by
  obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp hd
  rw [leg_mass p i true hs,leg_mass p i false hu,mul_mul_mul_comm]
  have h0 (j : Player) : prob (p (spoke i j)) true * prob (p (spoke i j)) false ≤ 1/4 := by
    simp only [prob,Bool.false_eq_true,↓reduceIte]
    linarith only [sq_nonneg (2*(p (spoke i j):ℝ)-1)]
  have nn (s : Bool) (A : Team) : 0 ≤ comparison p i s A :=
    Finset.prod_nonneg fun _ _ => prob_nonneg _ _
  have h := mul_le_mul (cmp_leg p true ((Finset.erase_subset _ _).trans hS) hk)
    (cmp_leg p false ((Finset.erase_subset _ _).trans hT) hk') (nn _ _) (prob_nonneg _ _)
  exact le_trans (mul_le_mul (h0 j) (h.trans (h0 k)) (mul_nonneg (nn _ _) (nn _ _))
    (by norm_num)) (by norm_num)

theorem hit_bound (ht : Admissible t) (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (hs : j ∈ S) (hu : j ∈ T)
    (hh : 1/8 < ratio t p i true S * ratio t p i false T) :
    ratio t p i true S * ratio t p i false T ≤ impact p t i j := by
  have hx := ratio_le t p true hS
  have hy := ratio_le t p false hT
  have h1 := (cyl_range t p true hS).2
  have h2 := (cyl_range t p false hT).2
  have hr := ratio_nn t p true hS
  have hv := ratio_nn t p false hT
  have hb := hv.trans (hy.trans h2)
  have hd : Disjoint (S.erase j) (T.erase j) := by
    by_contra hn
    exact hh.not_ge (((mul_le_mul (hx.trans h1) (hy.trans h2) hv (hr.trans (hx.trans h1))).trans
      (both_small p hS hT hs hu hn)).trans (by norm_num))
  let q := (p (spoke i j):ℝ)
  have h3 : q*(1-q) ≤ 1/4 := by linarith only [sq_nonneg (2*q-1)]
  have h4 : comparison p i true S*(1-q) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (show comparison p i true S ≤ q from cmp_leg p true hS hs)
      (sub_nonneg.mpr (p (spoke i j)).property.2)).trans h3
  have h5 : comparison p i false T*q ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (show comparison p i false T ≤ 1-q from cmp_leg p false hT hu)
      (p (spoke i j)).property.1).trans (by linarith only [h3])
  have h6 := slope (q:=1-q) hr hx h1 (ratio_exact _ _ _ hS) hb
    (by linarith only [h4,hh,mul_le_mul_of_nonneg_left (hy.trans h2) hr])
  have h7 := slope (q:=q) hv hy h2 (ratio_exact _ _ _ hT) hr (by linarith only [h5,hh])
  have he := overlap p ht hS hT hs hu hd
  unfold q at h6 h7
  linarith only [h6,h7,he]

def Low (t : Tab) (p : Bias) (i : Player) :=
  ∀ j ∈ nbrs i, impact p t i j ≤ 1/8

theorem Low.disjoint (h : Low t p i) (ht : Admissible t) (s : Bool)
    (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (hh : 1/8 < ratio t p i (!s) S * ratio t p i s T) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro j hs hu
  cases s
  · exact hh.not_ge ((hit_bound ht hS hT hs hu hh).trans (h j (hS hs)))
  · rw [mul_comm] at hh
    exact hh.not_ge ((hit_bound ht hT hS hu hs hh).trans (h j (hS hs)))

end Overlap
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
