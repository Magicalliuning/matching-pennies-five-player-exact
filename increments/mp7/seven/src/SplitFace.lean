import BlockFace
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {t : Tab} {p : Bias} {u v w x y : ℝ} {r : Triangle} {S : Team}

theorem face_of_three (ht : Admissible t) (hc : S.card=3)
    (hh : 1/2 < 8*(avg p (raw t true S)*avg p (raw t false S))) :
    Small.Faces (avg p (raw t true S)) (avg p (raw t false S)) := by
  obtain ⟨r,hr⟩ := triangle_of_card hc
  subst S
  have hw (b : Bool) : avg p (raw t b r.team) = avg p (block t p b r.team) :=
    (patch_avg (internal r.team) p (raw t b r.team)).symm
  rw [hw,hw,r.law_first ht,r.law_first ht] at hh ⊢
  exact Small.mixed_face _ _ _ _ _ _ hh

theorem project_four (ht : Admissible t) (hc : S.card=3)
    (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hf : value 7 ≤ avg p (raw t true S)*u^2)
    (hg : value 7 ≤ avg p (raw t false S)*(1-u)^2)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  have h0 : 0 ≤ value 7 := le_trans (by norm_num [Vlo]) lower_numeric.le
  have ha := avg_nonneg (raw_nn t true S) p
  have hb := avg_nonneg (raw_nn t false S) p
  have h1 := mul_le_mul hf hg h0 (h0.trans hf)
  have h2 := pow_le_pow_left₀ (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
    (show u*(1-u) ≤ 1/4 by linarith only [sq_nonneg (2*u-1)]) 2
  have hh : 1/2 < 8*(avg p (raw t true S)*avg p (raw t false S)) := by
    linarith only [h1,necessary_product,mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb)]
  obtain ⟨z,hz,h|h⟩ := face_of_three ht hc hh
  · apply le_trans _ (balanced_dominates (m:=2) (by decide) hx rfl ((balance hx).mp he) hz hu)
    exact le_min (hf.trans (mul_le_mul_of_nonneg_right h.1 (sq_nonneg _)))
      (hg.trans (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)))
  have hv : 1-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  apply le_trans _ (balanced_dominates (m:=2) (by decide) hx rfl ((balance hx).mp he) hz hv)
  unfold tailScore
  rw [sub_sub_cancel]
  exact le_min (hg.trans (mul_le_mul_of_nonneg_right h.1 (sq_nonneg _)))
    (hf.trans (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)))

theorem projected_pair (ht : Admissible t) (hc : S.card=3)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hf : value 7 ≤ u*v*avg p (raw t true S))
    (hg : value 7 ≤ (1-u)*(1-v)*avg p (raw t false S))
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  have h0 : (u+v)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith only [hu.1,hv.1],by linarith only [hu.2,hv.2]⟩
  have h1 : u*v ≤ ((u+v)/2)^2 := by linarith only [sq_nonneg (u-v)]
  have h2 : (1-u)*(1-v) ≤ (1-(u+v)/2)^2 := by linarith only [sq_nonneg (u-v)]
  apply project_four (p:=p) ht hc h0 _ _ hx he
  · rw [mul_comm]
    exact hf.trans (mul_le_mul_of_nonneg_right h1 (avg_nonneg (raw_nn _ _ _) _))
  rw [mul_comm]
  exact hg.trans (mul_le_mul_of_nonneg_right h2 (avg_nonneg (raw_nn _ _ _) _))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
