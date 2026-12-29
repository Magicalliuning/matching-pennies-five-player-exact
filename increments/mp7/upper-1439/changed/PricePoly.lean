import CoreShape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
open Four Wedge
noncomputable section

def overCost (p m : ℝ) := 4*(1-p)*(p^2+(1-p^2)*(1-m)^2)
def budget (p m : ℝ) := 13/8*p-overCost p m-5/8*p*Phi p m

variable {p m : ℝ}
lemma reverse_scale {a b x : ℝ} (ha : a < x) (hb : x ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ x=(b+a*u)/(1+u) := by
  obtain ⟨u,hu,he⟩ := rescale (neg_le_neg hb) (neg_lt_neg ha)
  exact ⟨u,hu,by rw [show x= -((-b + -a*u)/(1+u)) by rw [←he,neg_neg]];ring⟩

lemma upper_left (hp : 29/100 ≤ p) (hp' : p < 43/100)
    (hm : 73/100 ≤ m) (hm' : m < 793/1000) : Phi p m ≤ bar := by
  obtain ⟨u,hu,he⟩ := rescale hp hp'
  obtain ⟨v,hv,hf⟩ := rescale hm hm'
  rw [he,hf,←sub_nonneg]
  unfold Phi bar
  field_simp
  ring_nf
  positivity

lemma upper_right (hp : 42/100 < p) (hp' : p ≤ 1/2)
    (hm : 73/100 ≤ m) (hm' : m < 79/100) : Phi p m ≤ bar := by
  obtain ⟨v,hv,hf⟩ := rescale hm hm'
  rcases lt_or_ge p (9/20) with hl|hl
  · obtain ⟨u,hu,he⟩ := reverse_scale hp hl.le
    rw [he,hf,←sub_nonneg]
    unfold Phi bar
    field_simp
    ring_nf
    positivity
  rcases lt_or_ge p (47/100) with ht|ht
  · obtain ⟨u,hu,he⟩ := rescale hl ht
    rw [he,hf,←sub_nonneg]
    unfold Phi bar
    field_simp
    ring_nf
    positivity
  obtain ⟨u,hu,he⟩ := reverse_scale (show 46/100<p by linarith) hp'
  rw [he,hf,←sub_nonneg]
  unfold Phi bar
  field_simp
  ring_nf
  positivity

lemma price_left (hp : 29/100 ≤ p) (hp' : p < 43/100)
    (hm : 793/1000 ≤ m) (hm' : m < 1) : 0 ≤ budget p m := by
  obtain ⟨u,hu,he⟩ := rescale hp hp'
  obtain ⟨v,hv,hf⟩ := rescale hm hm'
  rw [he,hf]
  unfold budget overCost Phi
  field_simp
  ring_nf
  positivity

lemma price_right (hp : 42/100 < p) (hp' : p ≤ 1/2)
    (hm : 79/100 ≤ m) (hm' : m < 1) : 0 ≤ budget p m := by
  obtain ⟨u,hu,he⟩ := reverse_scale hp hp'
  obtain ⟨v,hv,hf⟩ := rescale hm hm'
  rw [he,hf]
  unfold budget overCost Phi
  field_simp
  ring_nf
  positivity

lemma price_region (hp : p ∈ Set.Icc (29/100:ℝ) (1/2))
    (hm : m ∈ Set.Icc (73/100:ℝ) 1) (hh : bar < Phi p m) : 0 ≤ budget p m := by
  rcases hm.2.eq_or_lt with he|he
  · rw [he]
    unfold budget overCost Phi
    have he' : 16*p^2*(1-p)^2 ≤ 1 := by
      linarith only [pow_le_pow_left₀ (mul_nonneg
        (show 0 ≤ p by linarith [hp.1]) (show 0 ≤ 1-p by linarith [hp.2]))
        (show p*(1-p) ≤ 1/4 by linarith only [sq_nonneg (2*p-1)]) 2]
    linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ p by linarith [hp.1]),
      mul_nonneg (show 0 ≤ p by linarith [hp.1]) (sq_nonneg (2*p-1))]
  rcases lt_or_ge p (43/100) with h|h
  · exact price_left hp.1 h (le_of_not_gt fun h0 => hh.not_ge (upper_left hp.1 h hm.1 h0)) he
  · have h' : 42/100 < p := by linarith
    exact price_right h' hp.2 (le_of_not_gt fun h0 => hh.not_ge (upper_right h' hp.2 hm.1 h0)) he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
