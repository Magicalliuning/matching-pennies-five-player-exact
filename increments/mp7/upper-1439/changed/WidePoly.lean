import Lead

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
open Wedge
noncomputable section

def lo : ℝ := 1/8
def hi : ℝ := 7/40
def bar : ℝ := 1439/2000
def A (p u : ℝ) := 16*p*(1-p)*u*(1-p)^2
def B (p u : ℝ) := 16*p*(2-p)*(u*(p*(1-p)-u)+1/1600)
def line (p u : ℝ) := 2*bar*(1-p)^2-A p u-B p u
def disc (p u : ℝ) := 4*bar*B p u*(1-p)^2-(A p u+B p u)^2

lemma cert {p u : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : u=lo ∨ u=hi) :
    0 ≤ line p u ∨ 0 ≤ disc p u := by
  rcases lt_or_ge p (1/2) with h|h
  · obtain ⟨v,hv,he⟩ := rescale hp.1.le h
    left
    rcases hu with rfl|rfl <;> rw [he] <;> unfold line A B bar <;>
      first | unfold lo | unfold hi
    all_goals field_simp;ring_nf;positivity
  rcases lt_or_ge p (3/4) with h1|h1
  · obtain ⟨v,hv,he⟩ := rescale h h1
    right
    rcases hu with rfl|rfl <;> rw [he] <;> unfold disc A B bar <;>
      first | unfold lo | unfold hi
    all_goals field_simp;ring_nf;positivity
  rcases hu with rfl|rfl
  · rcases lt_or_ge p (21/25) with h2|h2
    · obtain ⟨v,hv,he⟩ := rescale h1 h2
      right;rw [he];unfold disc A B bar lo;field_simp;ring_nf;positivity
    · obtain ⟨v,hv,he⟩ := rescale h2 hp.2
      left;rw [he];unfold line A B bar lo;field_simp;ring_nf;positivity
  · obtain ⟨v,hv,he⟩ := rescale h1 hp.2
    left;rw [he];unfold line A B bar hi;field_simp;ring_nf;positivity

lemma ends {p u t : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : u=lo ∨ u=hi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A p u*t + B p u*t*(1-t) ≤ bar*(1-p)^2 := by
  have hq := sub_pos.mpr hp.2
  have h0 := hp.1
  have ha : u ∈ Set.Icc (0:ℝ) (7/40) := by rcases hu with rfl|rfl <;> norm_num [lo,hi]
  have hx : 16*p*(1-p)*u ≤ bar := by
    unfold bar
    linarith only [mul_le_mul_of_nonneg_right (sq_nonneg (2*p-1)) ha.1,ha.2]
  have hr : A p u ≤ bar*(1-p)^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  rcases cert hp hu with hd|hd
  · unfold line at hd
    have ht0 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg t),mul_nonneg hd ht0,
      mul_nonneg (mul_nonneg (show 0 ≤ bar by norm_num [bar]) (sq_nonneg (1-p))) (sq_nonneg (1-t))]
  · apply Four.quadratic _ hr ht
    · right
      unfold disc at hd
      linarith only [hd]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h0.le) hq.le) ha.1)
        (sq_nonneg _)

lemma between {u a b C : ℝ} (hu : u ∈ Set.Icc lo hi)
    (hx : a*lo+b ≤ C) (hy : a*hi+b ≤ C) : a*u+b ≤ C := by
  rcases le_total a 0 with h|h
  · exact (add_le_add_left (mul_le_mul_of_nonpos_left hu.1 h) _).trans hx
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left hu.2 h) _).trans hy

lemma side_bound {p u t : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    16*p*(1-p)*u*t*(1-p)^2 + 16*p*(2-p)*u*(p*(1-p)-u)*t*(1-t) ≤ bar*(1-p)^2 := by
  let a := 16*p*(1-p)*(1-p)^2*t + 16*p*(2-p)*(p*(1-p)-lo-hi)*t*(1-t)
  let b := 16*p*(2-p)*(lo*hi+1/1600)*t*(1-t)
  have h1 : a*lo+b ≤ bar*(1-p)^2 := by
    have h := ends (u:=lo) hp (.inl rfl) ht
    unfold a b
    unfold A B at h
    linarith only [h]
  have h2 : a*hi+b ≤ bar*(1-p)^2 := by
    have h := ends (u:=hi) hp (.inr rfl) ht
    unfold a b
    unfold A B at h
    linarith only [h]
  have h3 : u*(p*(1-p)-u) ≤ (p*(1-p)-lo-hi)*u + lo*hi + 1/1600 := by
    unfold lo hi
    linarith only [sq_nonneg (u-(1/8+7/40)/2)]
  have h4 := between hu h1 h2
  unfold a b at h4
  have h0 := hp.1
  have hq : 0 < 2-p := by linarith [hp.2]
  have hm := ht.1
  have hr := sub_nonneg.mpr ht.2
  linarith only [h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16*p*(2-p)*t*(1-t) by positivity)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wide
