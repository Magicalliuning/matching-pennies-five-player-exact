import ShiftRows
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality MeasureTheory
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool}
namespace Shift
open Overlap (Low peak_exists)

lemma low_bound (h : Low t p i) (ht : Admissible t) (hT : T ⊆ nbrs i)
    (hD : LocalBound t p p i s (ratio t p i s T)) (hv : 4*cap < cylinder t p i s T) :
    productScore p t ≤ 57/80 := by
  have h0 : 0 < ratio t p i s T := by
    have hh := (cyl_range t p s hT).2
    have hx := lt_trans (by norm_num [cap] : (0:ℝ)<4*cap) hv
    exact div_pos (sq_pos_of_pos hx) (hx.trans_le hh)
  have h1 : ratio t p i s T ≤ 1 := (ratio_le t p s hT).trans
    ((cyl_range t p s hT).2.trans (cmp_one p s hT))
  obtain ⟨v,hv'⟩ := peak_exists t p i s
  have ha := tight_lift hv' ht h hT rfl h0 hv
  have hb := hv'.keep h0 h1 hD
  have hh : 4096 * (headPoly p t * tailPoly p t)^2 ≤ (cap/ratio t p i s T)*ratio t p i s T := by
    cases s
    · exact local_product ht ha hb
    · rw [mul_comm (cap/_)]
      exact local_product ht hb ha
  rw [div_mul_cancel₀ _ h0.ne'] at hh
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 57/80)
  unfold productScore
  unfold cap at hh
  linarith only [hh]

theorem low_cap (ht : Admissible t) (h : Low t p i) : productScore p t ≤ 57/80 := by
  obtain ⟨A,hA,h1⟩ := maxima t p i true
  obtain ⟨B,hB,h2⟩ := maxima t p i false
  by_contra! hh
  have he : cap < ratio t p i true A * ratio t p i false B := by
    have hg := pow_lt_pow_left₀ hh (by norm_num) (by decide : 2 ≠ 0)
    unfold cap
    unfold productScore at hg
    linarith only [local_product ht h1 h2,hg]
  rcases le_total (cylinder t p i true A) (cylinder t p i false B) with hm|hm
  · exact hh.not_ge (low_bound h ht hB h2 ((low_sep h ht hA hB (s:=false) he).high hm))
  · rw [mul_comm] at he
    exact hh.not_ge (low_bound h ht hA h1 ((low_sep h ht hB hA (s:=true) he).high hm))


end Shift

theorem product_57 (ht : Admissible t) (p : Bias) :
    128*(headPoly p t * tailPoly p t) ≤ 57/80 := by
  by_contra! hh
  have hall (i : Player) : ∃ j, Lead p t i j := by
    have hn : ¬Overlap.Low t p i := fun hl => hh.not_ge (Shift.low_cap ht hl)
    unfold Overlap.Low at hn
    push Not at hn
    obtain ⟨j,hj,he⟩ := hn
    exact ⟨j,(Finset.mem_erase.mp hj).1.symm,he⟩
  have h := Packing.directed ht hall
  unfold productScore at h
  linarith only [h,pow_lt_pow_left₀ hh (by norm_num) (by decide : 2≠0)]

theorem measurable_57 (f : Profile 7) (hf : ∀ i, Measurable (f i)) :
    128 * (probAllHeads f * probAllTails f) ≤ 57/80 := by
  obtain ⟨p,t,ht,h1,h2⟩ := Pareto.dominate (by decide : 2 ≤ 7) f hf
  have hx : 0 ≤ probAllHeads f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => (f i (fun d => u d.1)).property.1))
  have hy : 0 ≤ probAllTails f := integral_nonneg
    (fun u => Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (f i (fun d => u d.1)).property.2))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hy (hx.trans h1))
    (by norm_num : (0:ℝ) ≤ 128)).trans (product_57 ht p)

theorem value_57 : value 7 < 74609/1000000 := by
  obtain ⟨p,t,w,h⟩ := least_exists
  have he := product_57 h.admissible p
  rw [h.balancedH,h.balancedT] at he
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 74609/1000000)
  linarith only [he]

theorem interval57 :
    69549009835414900077725332562511 / (10:ℝ)^33 < value 7 ∧ value 7 < 74609/1000000 :=
  ⟨lower_numeric,value_57⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
