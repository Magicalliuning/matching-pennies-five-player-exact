import PathBound
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Fork
open Wedge
noncomputable section

def l₁ (p : ℝ) := 29/25-7/40*p
def l₂ (p : ℝ) := 111/80-p/2
def l₃ (p : ℝ) := 63/40-3/4*p
def slope (p : ℝ) := min (l₁ p) (min (l₂ p) (l₃ p))
def line (p : ℝ) := 3*p/2-461/1000
def V (p m : ℝ) := 1-p*(2-p)*m
def cert (p m a : ℝ) := V p m-4*p^2*m*(2*V p m-a*p*(1-m))^2

variable {p m x : ℝ}

lemma slope_left (h : p ≤ 7/10) : slope p=l₁ p := by
  unfold slope
  apply min_eq_left
  unfold l₁ l₂ l₃
  apply le_min <;> linarith
lemma slope_middle (h : 7/10 ≤ p) (h' : p ≤ 3/4) : slope p=l₂ p := by
  unfold slope l₁ l₂ l₃
  rw [min_eq_left (by linarith : (111:ℝ)/80-p/2 ≤ 63/40-3/4*p)]
  exact min_eq_right (by linarith)
lemma slope_right (h : 3/4 ≤ p) : slope p=l₃ p := by
  unfold slope l₁ l₂ l₃
  rw [min_eq_right (by linarith : (63:ℝ)/40-3/4*p ≤ 111/80-p/2)]
  exact min_eq_right (by linarith)

lemma slope_nn (h : p ≤ 1) : 0 ≤ slope p := by
  unfold slope l₁ l₂ l₃
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

lemma slope_bound (h : p ≤ 1) : slope p ≤ 2-p := by
  refine le_trans (min_le_of_right_le (min_le_right _ _)) ?_
  unfold l₃
  linarith

lemma slope_sq (h : p ∈ Set.Icc (0:ℝ) 1) : 7/5*(slope p)^2 ≤ 2-p^2 := by
  rcases le_total p (7/10) with h1|h1
  · rw [slope_left h1]
    unfold l₁
    linarith only [h.1,h1,mul_nonneg h.1 (sub_nonneg.mpr h1)]
  rcases le_total p (3/4) with h2|h2
  · rw [slope_middle h1 h2]
    unfold l₂
    linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  rw [slope_right h2]
  unfold l₃
  linarith only [h2,h.2,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h.2)]

lemma slope_pair {q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    7/5*slope p*slope q ≤ 2-p*q := by
  have h1 : p*q ≤ 1 := mul_le_one₀ hp.2 hq.1 hq.2
  have hx := slope_sq hp
  have hy := slope_sq hq
  apply le_of_sq_le_sq _ (by linarith)
  linarith only [mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx),
    sq_nonneg (p-q)]

lemma line_cap (hp : 7/10 ≤ p) : p*(1-p)*line p ≤ 1/8 := by
  have h0 : 0 ≤ p-7/10 := sub_nonneg.mpr hp
  unfold line
  linarith only [mul_nonneg h0 (sq_nonneg (p-73/100)),
    sq_nonneg (p-728/1000),sq_nonneg (p-732/1000)]

lemma piece0 (hp : 0 ≤ p) (hr : p < 1/2) (hm : 1/2 ≤ m) (hu : m < 1) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece1 (hp : 1/2 ≤ p) (hr : p < 7/10) (hm : 1/2 ≤ m) (hu : m < 5/8) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece2 (hp : 1/2 ≤ p) (hr : p < 7/10) (hm : 5/8 ≤ m) (hu : m < 3/4) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece3 (hp : 1/2 ≤ p) (hr : p < 3/5) (hm : 3/4 ≤ m) (hu : m < 7/8) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece4 (hp : 1/2 ≤ p) (hr : p < 3/5) (hm : 7/8 ≤ m) (hu : m < 1) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece5 (hp : 3/5 ≤ p) (hr : p < 7/10) (hm : 3/4 ≤ m) (hu : m < 1) :
    0 ≤ cert p m (l₁ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V l₁
  field_simp
  ring_nf
  positivity

lemma piece6 (hp : 7/10 ≤ p) (hr : p < 3/4) (hm : 0 ≤ x) (hu : x < 1/4) :
    0 ≤ cert p (line p+(1-line p)*x) (l₂ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V line l₂
  field_simp
  ring_nf
  positivity

lemma piece7 (hp : 7/10 ≤ p) (hr : p < 3/4) (hm : 1/4 ≤ x) (hu : x < 1/2) :
    0 ≤ cert p (line p+(1-line p)*x) (l₂ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V line l₂
  field_simp
  ring_nf
  positivity

lemma piece8 (hp : 7/10 ≤ p) (hr : p < 3/4) (hm : 1/2 ≤ x) (hu : x < 1) :
    0 ≤ cert p (line p+(1-line p)*x) (l₂ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V line l₂
  field_simp
  ring_nf
  positivity

lemma piece9 (hp : 3/4 ≤ p) (hr : p < 43/50) (hm : 0 ≤ x) (hu : x < 1) :
    0 ≤ cert p (line p+(1-line p)*x) (l₃ p) := by
  obtain ⟨u,h1,he⟩ := rescale hp hr
  obtain ⟨v,h2,hf⟩ := rescale hm hu
  rw [he,hf]
  unfold cert V line l₃
  field_simp
  ring_nf
  positivity

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Fork
