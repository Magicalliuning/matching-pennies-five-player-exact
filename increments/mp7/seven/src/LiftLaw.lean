import LiftScalar
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Tilt
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool} {D : ℝ}

structure Peak (t : Tab) (p : Bias) (i : Player) (s : Bool) (v : Player → ℝ) : Prop where
  nn : ∀ j, 0 ≤ v j
  hit : ∀ j ∈ nbrs i, ∃ S ⊆ nbrs i, j ∈ S ∧ v j = ratio t p i s S
  top : ∀ S ⊆ nbrs i, ∀ j ∈ S, ratio t p i s S ≤ v j

lemma peak_exists (t : Tab) (p : Bias) (i : Player) (s : Bool) : ∃ v, Peak t p i s v := by
  have h (j : Player) : ∃ x : ℝ, 0 ≤ x ∧
      (j ∈ nbrs i → ∃ S ⊆ nbrs i, j ∈ S ∧ x = ratio t p i s S) ∧
      ∀ S ⊆ nbrs i, j ∈ S → ratio t p i s S ≤ x := by
    by_cases hj : j ∈ nbrs i
    · let L := (nbrs i).powerset.filter fun S => j ∈ S
      have hl : L.Nonempty := ⟨nbrs i,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hj⟩⟩
      obtain ⟨A,hA,hm⟩ := Finset.exists_max_image L (ratio t p i s) hl
      obtain ⟨hr,hu⟩ := Finset.mem_filter.mp hA
      have ha := Finset.mem_powerset.mp hr
      exact ⟨_,ratio_nn t p s ha,fun _ => ⟨A,ha,hu,rfl⟩,fun _ hS he =>
        hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,he⟩)⟩
    · exact ⟨0,le_rfl,fun hh => (hj hh).elim,fun _ hS h' => (hj (hS h')).elim⟩
  choose v hv hh using h
  exact ⟨v,hv,fun j => (hh j).1,fun S hS j => (hh j).2 S hS⟩

variable {v : Player → ℝ}
def Peak.law (h : Peak t p i s v) (hD : 0 < D) : Bias := fun d =>
  let q := prob (p d) s
  let z := adj D (v (tip i d)) q
  have hz : z ∈ Set.Icc (0:ℝ) q := adj_range (h.nn _) (prob_range _ _) hD.le
  have hu : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (prob_range _ _).2⟩
  if s then ⟨z,hu⟩ else ⟨1-z,sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩

lemma Peak.at_leg (h : Peak t p i s v) (hD : 0 < D) (hj : j ∈ nbrs i) :
    prob (h.law hD (spoke i j)) s = adj D (v j) (prob (p (spoke i j)) s) := by
  cases s <;> simp [prob,Peak.law,tip_spoke hj]

lemma keep_product (S : Team) (q r v : Player → ℝ) {u : ℝ}
    (hD : 0 < D) (hu : D ≤ 1) (h : ∀ j ∈ S, q j ∈ Set.Icc (0:ℝ) 1)
    (hadj : ∀ j ∈ S, r j = adj D (v j) (q j))
    (h0 : 0 ≤ u) (hb : u ≤ ∏ j ∈ S, q j)
    (hv : ∀ j ∈ S, u^2 ≤ (∏ j ∈ S, q j)*v j)
    (hcap : u^2 ≤ (∏ j ∈ S, q j)*D) :
    u^2 ≤ (∏ j ∈ S, r j)*D := by
  have hsq (i) (hi : i ∈ S) : q i^2 ≤ r i := by rw [hadj i hi];exact adj_sq (h i hi) hD hu
  have hr (i) (hi : i ∈ S) := (sq_nonneg _).trans (hsq i hi)
  by_cases he : ∀ i ∈ S, r i = q i
  · rwa [Finset.prod_congr rfl he]
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  have hj (j) (hj : j ∈ S) (h' : r j ≠ q j) :
      q j^2 ≤ Real.sqrt D*r j ∧ q j*v j ≤ D*r j := by
    rw [hadj j hj] at h' ⊢
    exact adj_changed (h j hj).1 hD h'
  rw [← Finset.mul_prod_erase S r hi]
  by_cases hne : ∀ j ∈ S.erase i, r j = q j
  · rw [Finset.prod_congr rfl hne]
    have ha := hv i hi
    rw [←Finset.mul_prod_erase S q hi] at ha
    have hn : 0 ≤ ∏ j ∈ S.erase i, q j :=
      Finset.prod_nonneg (fun j ht => (h j (Finset.mem_erase.mp ht).2).1)
    linarith only [ha,mul_le_mul_of_nonneg_right (hj i hi hi').2 hn]
  push Not at hne
  obtain ⟨j,hj0,hj1⟩ := hne
  have hjs := (Finset.mem_erase.mp hj0).2
  rw [←Finset.mul_prod_erase S q hi,← Finset.mul_prod_erase _ q hj0] at hb
  rw [← Finset.mul_prod_erase _ r hj0]
  let T := (S.erase i).erase j
  have hT : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have he' : (∏ k ∈ T, q k)^2 ≤ ∏ k ∈ T, r k := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun k hk => hsq k (hT hk))
  have htwo := mul_le_mul (hj i hi hi').1 (hj j hjs hj1).1 (sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg D) (hr i hi))
  rw [mul_mul_mul_comm (Real.sqrt D),← sq, Real.sq_sqrt hD.le] at htwo
  rw [← mul_assoc] at hb
  rw [← mul_assoc,mul_right_comm _ _ D,mul_comm _ D]
  refine (pow_le_pow_left₀ h0 hb 2).trans ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul htwo he' (sq_nonneg _) (mul_nonneg hD.le (mul_nonneg (hr _ hi) (hr _ hjs)))

theorem Peak.keep (h : Peak t p i s v) (hD : 0 < D) (hu : D ≤ 1)
    (hc : LocalBound t p p i s D) : LocalBound t p (h.law hD) i s D := by
  refine ⟨hD.le,fun S hS => ?_⟩
  apply keep_product S (fun j => prob (p (spoke i j)) s)
    (fun j => prob (h.law hD (spoke i j)) s) v hD hu (fun _ _ => prob_range _ _)
    (fun j hj => h.at_leg hD (hS hj)) (cyl_nn _ _ _ _ _) (cyl_range t p s hS).2 _
    (hc.2 S hS)
  intro j hj
  rw [←ratio_exact t p s hS]
  exact mul_le_mul_of_nonneg_left (h.top S hS j hj)
    ((cyl_range t p s hS).1.trans (cyl_range t p s hS).2)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
