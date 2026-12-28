import TiltScalar
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {x y a b D : ℝ} {i j : Player} {S T : Team} {t : Tab} {p : Bias}

lemma cyl_nn (t : Tab) (p : Bias) (i : Player) (s : Bool) (S : Team) :
    0 ≤ cylinder t p i s S :=
  avg_nonneg (fun z => mul_nonneg (face_range _ _).1 (beam_range i s S z).1) p

def tip (i : Player) (d : Axis) : Player := by
  classical
  exact if h : ∃ j ∈ nbrs i, spoke i j = d then h.choose else i

lemma tip_spoke (hj : j ∈ nbrs i) : tip i (spoke i j) = j := by
  have h : ∃ k ∈ nbrs i, spoke i k = spoke i j := ⟨j,hj,rfl⟩
  unfold tip
  rw [dif_pos h]
  exact spoke_unique h.choose_spec.1 hj h.choose_spec.2

def shiftLaw (t : Tab) (p : Bias) (i : Player) (s : Bool) (D : ℝ) (hD : 0 < D) : Bias :=
  fun d =>
    let v := cylinder t p i s {tip i d}
    let q := prob (p d) s
    let z := adj D v q
    have hz : z ∈ Set.Icc (0:ℝ) q := adj_range (cyl_nn _ _ _ _ _) (prob_range _ _) hD.le
    have hu : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans (prob_range _ _).2⟩
    if s then ⟨z,hu⟩ else ⟨1-z,sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩

lemma shifted (t : Tab) (p : Bias) (s : Bool) (hD : 0 < D) (hj : j ∈ nbrs i) :
    prob (shiftLaw t p i s D hD (spoke i j)) s =
      adj D (cylinder t p i s {j}) (prob (p (spoke i j)) s) := by
  cases s <;> simp [prob,shiftLaw,tip_spoke hj]

lemma adj_sq {q v : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hD : 0 < D) (hu : D ≤ 1) :
    q^2 ≤ adj D v q := by
  have h := Real.sqrt_pos.mpr hD
  have ht := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_one] at ht
  unfold adj
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ hq.1
  apply le_min hq.2
  exact le_max_of_le_right ((le_div_iff₀ h).mpr (mul_le_of_le_one_right hq.1 ht))

lemma adj_changed {q v : ℝ} (hq : 0 ≤ q) (hD : 0 < D) (he : adj D v q ≠ q) :
    q^2 ≤ Real.sqrt D * adj D v q ∧ q*v ≤ D*adj D v q := by
  have h : max (v/D) (q/Real.sqrt D) < 1 := by
    by_contra! hn
    exact he (by unfold adj;rw [min_eq_left hn,mul_one])
  unfold adj
  rw [min_eq_right h.le]
  have hl := (div_le_iff₀ (Real.sqrt_pos.mpr hD)).mp (le_max_right (v/D) (q/Real.sqrt D))
  have hv := (div_le_iff₀ hD).mp (le_max_left (v/D) (q/Real.sqrt D))
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl hq],
    by linarith only [mul_le_mul_of_nonneg_left hv hq]⟩

lemma protected_prod (S : Team) (q q' v : Player → ℝ)
    (hD : 0 < D) (hu : D ≤ 1) (h : ∀ i ∈ S, q i ∈ Set.Icc (0:ℝ) 1)
    (hadj : ∀ i ∈ S, q' i = adj D (v i) (q i))
    {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ ∏ i ∈ S, q i) (hv : ∀ i ∈ S, r ≤ v i)
    (hcap : r^2 ≤ (∏ i ∈ S, q i)*D) :
    r^2 ≤ (∏ i ∈ S, q' i)*D := by
  have hb' (i) (hi : i ∈ S) : q i^2 ≤ q' i := by rw [hadj i hi];exact adj_sq (h i hi) hD hu
  have hq (i) (hi : i ∈ S) : 0 ≤ q' i := (sq_nonneg _).trans (hb' i hi)
  by_cases he : ∀ i ∈ S, q' i = q i
  · rwa [Finset.prod_congr rfl he]
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  have hj (j) (hj : j ∈ S) (h' : q' j ≠ q j) :
      q j^2 ≤ Real.sqrt D*q' j ∧ q j*v j ≤ D*q' j := by
    rw [hadj j hj] at h' ⊢
    exact adj_changed (h j hj).1 hD h'
  rw [← Finset.mul_prod_erase S q hi] at hb
  rw [← Finset.mul_prod_erase S q' hi]
  by_cases hne : ∀ j ∈ S.erase i, q' j = q j
  · rw [Finset.prod_congr rfl hne]
    have hr' := (mul_le_mul_of_nonneg_left (hv i hi) (h i hi).1).trans (hj i hi hi').2
    have h0 : 0 ≤ ∏ j ∈ S.erase i, q j :=
      Finset.prod_nonneg (fun j ht => (h j (Finset.mem_erase.mp ht).2).1)
    linarith only [mul_le_mul_of_nonneg_right hr' h0,mul_le_mul_of_nonneg_left hb hr]
  push Not at hne
  obtain ⟨j,hj0,hj1⟩ := hne
  have hjs := (Finset.mem_erase.mp hj0).2
  rw [← Finset.mul_prod_erase _ q hj0] at hb
  rw [← Finset.mul_prod_erase _ q' hj0]
  let T := (S.erase i).erase j
  have hT : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have he' : (∏ k ∈ T, q k)^2 ≤ ∏ k ∈ T, q' k := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun k hk => hb' k (hT hk))
  have htwo := mul_le_mul (hj i hi hi').1 (hj j hjs hj1).1 (sq_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg D) (hq i hi))
  rw [mul_mul_mul_comm (Real.sqrt D),← sq, Real.sq_sqrt hD.le] at htwo
  rw [← mul_assoc] at hb
  rw [← mul_assoc,mul_right_comm _ _ D,mul_comm _ D]
  refine (pow_le_pow_left₀ hr hb 2).trans ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul htwo he' (sq_nonneg _) (mul_nonneg hD.le (mul_nonneg (hq i hi) (hq j hjs)))

lemma protect (t : Tab) (p : Bias) (i : Player) (s : Bool) (hD : 0 < D) (hu : D ≤ 1)
    (h : LocalBound t p p i s D) :
    LocalBound t p (shiftLaw t p i s D hD) i s D := by
  refine ⟨hD.le,fun S hS => ?_⟩
  apply protected_prod S (fun j => prob (p (spoke i j)) s)
    (fun j => prob (shiftLaw t p i s D hD (spoke i j)) s)
    (fun j => cylinder t p i s {j}) hD hu (fun _ _ => prob_range _ _)
    (fun j hj => shifted _ _ _ _ (hS hj)) (cyl_nn _ _ _ _ _) (cyl_range t p s hS).2
    (fun j hj => cyl_mono t p i s (Finset.singleton_subset_iff.mpr hj))
  exact h.2 S hS

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Tilt
