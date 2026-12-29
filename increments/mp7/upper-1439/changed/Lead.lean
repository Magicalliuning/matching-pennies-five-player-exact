import LiftRows
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool}
namespace Overlap

lemma Low.bound (h : Low t p i) (ht : Admissible t) (hT : T ⊆ nbrs i)
    (hD : LocalBound t p p i s (ratio t p i s T)) (hv : 4*cap < cylinder t p i s T) :
    productScore p t ≤ 1439/2000 := by
  have h0 : 0 < ratio t p i s T := by
    have hh := (cyl_range t p s hT).2
    have hx := lt_trans (by norm_num [cap] : (0:ℝ)<4*cap) hv
    exact div_pos (sq_pos_of_pos hx) (hx.trans_le hh)
  have h1 : ratio t p i s T ≤ 1 := (ratio_le t p s hT).trans
    ((cyl_range t p s hT).2.trans (cmp_one p s hT))
  obtain ⟨v,hv'⟩ := peak_exists t p i s
  have ha := hv'.lift ht h hT rfl h0 hv
  have hb := hv'.keep h0 h1 hD
  have hh : 4096 * (headPoly p t * tailPoly p t)^2 ≤ (cap/ratio t p i s T)*ratio t p i s T := by
    cases s
    · exact local_product ht ha hb
    · rw [mul_comm (cap/_)]
      exact local_product ht hb ha
  rw [div_mul_cancel₀ _ h0.ne'] at hh
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1439/2000)
  unfold productScore
  unfold cap at hh
  linarith only [hh]

theorem low_cap (ht : Admissible t) (h : Low t p i) : productScore p t ≤ 1439/2000 := by
  obtain ⟨A,hA,h1⟩ := maxima t p i true
  obtain ⟨B,hB,h2⟩ := maxima t p i false
  by_contra! hh
  have he : cap < ratio t p i true A * ratio t p i false B := by
    have hg := pow_lt_pow_left₀ hh (by norm_num) (by decide : 2 ≠ 0)
    unfold cap
    unfold productScore at hg
    linarith only [local_product ht h1 h2,hg]
  rcases le_total (cylinder t p i true A) (cylinder t p i false B) with hm|hm
  · exact hh.not_ge (h.bound ht hB h2 ((h.sep ht hA hB (s:=false) he).high hm))
  · rw [mul_comm] at he
    exact hh.not_ge (h.bound ht hA h1 ((h.sep ht hB hA (s:=true) he).high hm))

end Overlap

def Rising (p : Bias) (t : Tab) : Prop := 1439/2000 < productScore p t

theorem Rising.leads (h : Rising p t) (ht : Admissible t) (i : Player) :
    ∃ j, Lead p t i j := by
  have hh : ¬ Overlap.Low t p i := fun hl => not_lt.mpr (Overlap.low_cap ht hl) h
  unfold Overlap.Low at hh
  push Not at hh
  obtain ⟨j,hj,he⟩ := hh
  exact ⟨j,(Finset.mem_erase.mp hj).1.symm,he⟩

theorem Rising.chain (h : Rising p t) (ht : Admissible t) :
    ∃ r : Triangle, Lead p t r.i r.j ∧ Lead p t r.j r.k := by
  choose f hf using h.leads ht
  obtain ⟨i,hi⟩ := odd_path f (fun j => (hf j).1)
  exact ⟨⟨i,f i,f (f i),(hf i).1,(hf _).1,hi⟩,hf i,hf _⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
