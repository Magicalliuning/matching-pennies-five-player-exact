import StrongPairs

/-! Two local cylinders of opposite colours. Disjoint subsets of spokes
are independent, even when the two intersections with the response are
not. All constants below are exact. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {i j k : Player} {S T : Team} {p : Bias} {t : Tab}

def beam (i : Player) (b : Bool) (S : Team) (z : Roll) :=
  ∏ j ∈ S, lamp (spoke i j) b z

lemma spoke_unique (hj : j ∈ nbrs i) (hk : k ∈ nbrs i) (he : spoke i j = spoke i k) :
    j = k := by
  have h1 := (Finset.mem_erase.mp hj).1
  have h2 := (Finset.mem_erase.mp hk).1
  have h3 : j ∈ (spoke i j).val := by simp [spoke,h1.symm]
  rw [he] at h3
  simpa [spoke,h2.symm,h1] using h3

lemma beam_uses (i : Player) (b : Bool) (S : Team) :
    Uses (S.image (spoke i)) (beam i b S) := by
  intro x y h
  apply Finset.prod_congr rfl
  intro j hj
  unfold lamp
  rw [h (spoke i j) (Finset.mem_image_of_mem _ hj)]

lemma beams_disjoint (hs : S ⊆ nbrs i) (ht : T ⊆ nbrs i) (h : Disjoint S T) :
    Disjoint (S.image (spoke i)) (T.image (spoke i)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨j,hj,h1⟩ := Finset.mem_image.mp hd
  obtain ⟨k,hk,h2⟩ := Finset.mem_image.mp hd'
  obtain rfl := spoke_unique (hs hj) (ht hk) (h1.trans h2.symm)
  exact Finset.disjoint_left.mp h hj hk

lemma beam_mass (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) :
    avg p (beam i b S) = comparison p i b S := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,comparison]
    exact avg_one p
  | @insert j S hj ih =>
    have hn : j ∈ nbrs i := hs (Finset.mem_insert_self _ _)
    have hS : S ⊆ nbrs i := (Finset.subset_insert _ _).trans hs
    have hd : Disjoint {spoke i j} (S.image (spoke i)) := by
      apply Finset.disjoint_singleton_left.mpr
      intro hmem
      obtain ⟨k,hk,hk'⟩ := Finset.mem_image.mp hmem
      have he := spoke_unique (hS hk) hn hk'
      exact hj (he ▸ hk)
    rw [show beam i b (insert j S) = fun z => lamp (spoke i j) b z * beam i b S z by
      funext z; simp only [beam,Finset.prod_insert hj]]
    rw [(lamp_uses _ _).indep (beam_uses _ _ _) hd,ih hS,lamp_mass]
    unfold comparison
    rw [Finset.prod_insert hj]

lemma lamp_range (d : Axis) (b : Bool) (z : Roll) :
    lamp d b z ∈ Set.Icc (0:ℝ) 1 := by unfold lamp;split <;> norm_num

lemma beam_range (i : Player) (b : Bool) (S : Team) (z : Roll) :
    beam i b S z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (lamp_range _ _ _).1),
    Finset.prod_le_one (fun _ _ => (lamp_range _ _ _).1) (fun _ _ => (lamp_range _ _ _).2)⟩

lemma cyl_range (t : Tab) (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) :
    cylinder t p i b S ∈ Set.Icc (0:ℝ) (comparison p i b S) := by
  rw [← beam_mass p b hs]
  refine ⟨avg_nonneg (fun z => mul_nonneg (face_range _ _).1 (beam_range _ _ _ z).1) _,
    avg_mono p (fun z => ?_)⟩
  exact mul_le_of_le_one_left (beam_range _ _ _ z).1 (face_range _ _).2

lemma cyl_mono (t : Tab) (p : Bias) (i : Player) (b : Bool) (h : S ⊆ T) :
    cylinder t p i b T ≤ cylinder t p i b S := by
  apply avg_mono
  intro z
  unfold event
  apply mul_le_mul_of_nonneg_left _ (face_range _ _).1
  rw [← Finset.prod_sdiff h]
  exact mul_le_of_le_one_left (beam_range _ _ _ z).1 (beam_range _ _ _ z).2

lemma beam_union_point {a b x : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x*a + (1-x)*b ≤ a+b-a*b := by
  have hu := mul_nonneg (mul_nonneg hx.1 hb.1) (sub_nonneg.mpr ha.2)
  have hv := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha.1) (sub_nonneg.mpr hb.2)
  linarith only [hu,hv]

lemma cyl_sum (t : Tab) (p : Bias) (hs : S ⊆ nbrs i) (ht : T ⊆ nbrs i)
    (h : Disjoint S T) :
    cylinder t p i true S + cylinder t p i false T ≤
      comparison p i true S + comparison p i false T -
        comparison p i true S * comparison p i false T := by
  rw [← beam_mass p _ hs,← beam_mass p _ ht,
    ← (beam_uses _ true _).indep (beam_uses _ false _) (beams_disjoint hs ht h)]
  unfold cylinder
  rw [← avg_add,← avg_add,← avg_sub]
  apply avg_mono
  intro z
  exact beam_union_point (beam_range _ _ _ _) (beam_range _ _ _ _) (output t i z).property

lemma cmp_one (p : Bias) (b : Bool) (hs : S ⊆ nbrs i) : comparison p i b S ≤ 1 := by
  rw [← beam_mass p _ hs]
  exact (avg_mono p (g:=fun _ => 1) (fun z => (beam_range i b S z).2)).trans_eq (avg_one _)

lemma scalar_cyl_aux {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ a) (hb : y ≤ b) (hc : x+y ≤ a+b-a*b) (hd : x ≤ y)
    (he : x+y ≤ 1) : 27*(x*y)^2 ≤ 4*(a*b) := by
  have h1 : x*y ≤ a*b*(1-x) := by
    linarith only [mul_le_mul_of_nonneg_left hc hx,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hd.trans hb))]
  have h2 : 27*x*y*(1-x) ≤ 4 := by
    have hy' : y ≤ 1-x := by linarith
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hx) (hy.trans hy')
    linarith only [h3,mul_nonneg (sq_nonneg (3*x-1)) (show 0 ≤ 4-3*x by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (hx.trans ha) (hy.trans hb))]

lemma scalar_cyl {x y a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) a)
    (hy : y ∈ Set.Icc (0:ℝ) b) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : x+y ≤ a+b-a*b) : 27*(x*y)^2 ≤ 4*(a*b) := by
  have he : x+y ≤ 1 := by linarith only [hc,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  rcases le_total x y with h|h
  · exact scalar_cyl_aux hx.1 hy.1 hx.2 hy.2 hc h he
  · rw [mul_comm x y,mul_comm a b]
    exact scalar_cyl_aux hy.1 hx.1 hy.2 hx.2 (by linarith) h (by linarith)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
