import Outside

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
open Wedge
noncomputable section

def tau : ℝ := (1651/2000)^2
def Phi (p m : ℝ) := 16*(1-p)^2*m^2*((1-m)^2+p^2*m*(2-m))
def Psi (p t : ℝ) := -3+(-1+2*p+2*p^2)*t + (2-p+2*p^2)*(t^2+t^3)
def line (p : ℝ) := 1083/1000-19/40*p

lemma rectangle_wide {p m : ℝ} (hp : 9/25 ≤ p) (hp' : p < 51/100)
    (hm : 3/5 ≤ m) (hm' : m < 2/3) :
    Phi p m+(1-m)^2*(1-2*m^2) ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma rectangle_narrow {p m : ℝ} (hp : 8/25 ≤ p) (hp' : p < 51/100)
    (hm : 2/3 ≤ m) (hm' : m < 71/100) :
    Phi p m+(1-m)^2*(1-2*m^2) ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma rectangle_left {p m : ℝ} (hp : 3/10 ≤ p) (hp' : p < 2/5)
    (hm : 2/3 ≤ m) (hm' : m < 73/100) :
    Phi p m ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma rectangle_right {p m : ℝ} (hp : 2/5 ≤ p) (hp' : p < 51/100)
    (hm : 2/3 ≤ m) (hm' : m < 73/100) :
    Phi p m ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma rectangle_third {p m : ℝ} (hp : 1/5 ≤ p) (hp' : p < 1/3)
    (hm : 73/100 ≤ m) (hm' : m < 7/8) :
    Phi p m ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma rectangle_edge {p m : ℝ} (hp : 1/5 ≤ p) (hp' : p < 29/100)
    (hm : 7/8 ≤ m) (hm' : m < 1) :
    Phi p m ≤ tau := by
  obtain ⟨x,hx,h1⟩ := rescale hp hp'
  obtain ⟨y,hy,h2⟩ := rescale hm hm'
  rw [h1,h2,← sub_nonneg]
  unfold Phi tau
  field_simp
  ring_nf
  positivity

lemma line_psi {p : ℝ} (hl : 1/3 ≤ p) (hr : p < 39/100) : 0 ≤ Psi p (line p) := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold Psi line
  field_simp
  ring_nf
  positivity

lemma line_phi {p : ℝ} (hl : 1/3 ≤ p) (hr : p < 39/100) :
    Phi p ((line p)^3) ≤ tau := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he,← sub_nonneg]
  unfold Phi line tau
  field_simp
  ring_nf
  positivity

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
