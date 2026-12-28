import SharpGlobal
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
open Wedge
noncomputable section

def lo : ℝ := 9/64
def hi : ℝ := 4/25
def target : ℝ := (33/40)^2
def A (p u : ℝ) := 16*p*(1-p)*u*(1-p)^2
def B (p u : ℝ) := 16*p*(2-p)*(u*(p*(1-p)-u)+1/10000)
def easy (p u : ℝ) := target*(1-p)^2 - A p u - B p u/4
def disc (p u : ℝ) := 4*target*B p u*(1-p)^2 - (A p u+B p u)^2

lemma part_a {p : ℝ} (hl : 0 ≤ p) (hr : p < 37/100) : 0 ≤ easy p lo := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold easy target A B lo
  field_simp
  ring_nf
  positivity

lemma part_b {p : ℝ} (hl : 0 ≤ p) (hr : p < 37/100) : 0 ≤ easy p hi := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold easy target A B hi
  field_simp
  ring_nf
  positivity

lemma part_c {p : ℝ} (hl : 37/100 ≤ p) (hr : p < 59/100) : 0 ≤ disc p lo := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold disc target A B lo
  field_simp
  ring_nf
  positivity

lemma part_d {p : ℝ} (hl : 59/100 ≤ p) (hr : p < 7/10) : 0 ≤ disc p lo := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold disc target A B lo
  field_simp
  ring_nf
  positivity

lemma part_e {p : ℝ} (hl : 7/10 ≤ p) (hr : p < 81/100) : 0 ≤ disc p lo := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold disc target A B lo
  field_simp
  ring_nf
  positivity

lemma part_f {p : ℝ} (hl : 37/100 ≤ p) (hr : p < 23/40) : 0 ≤ disc p hi := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold disc target A B hi
  field_simp
  ring_nf
  positivity

lemma part_g {p : ℝ} (hl : 23/40 ≤ p) (hr : p < 39/50) : 0 ≤ disc p hi := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold disc target A B hi
  field_simp
  ring_nf
  positivity

lemma part_h {p : ℝ} (hl : 81/100 ≤ p) (hr : p < 1) : 0 ≤ easy p lo := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold easy target A B lo
  field_simp
  ring_nf
  positivity

lemma part_i {p : ℝ} (hl : 39/50 ≤ p) (hr : p < 1) : 0 ≤ easy p hi := by
  obtain ⟨u,hu,he⟩ := rescale hl hr
  rw [he]
  unfold easy target A B hi
  field_simp
  ring_nf
  positivity

lemma cert {p u : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : u=lo ∨ u=hi) :
    0 ≤ easy p u ∨ 0 ≤ disc p u := by
  rcases lt_or_ge p (37/100) with h1|h1
  · rcases h with rfl|rfl
    · exact .inl (part_a hp.1.le h1)
    · exact .inl (part_b hp.1.le h1)
  rcases h with rfl|rfl
  · rcases lt_or_ge p (59/100) with h2|h2
    · exact .inr (part_c h1 h2)
    rcases lt_or_ge p (7/10) with h3|h3
    · exact .inr (part_d h2 h3)
    rcases lt_or_ge p (81/100) with h4|h4
    · exact .inr (part_e h3 h4)
    · exact .inl (part_h h4 hp.2)
  · rcases lt_or_ge p (23/40) with h2|h2
    · exact .inr (part_f h1 h2)
    rcases lt_or_ge p (39/50) with h3|h3
    · exact .inr (part_g h2 h3)
    · exact .inl (part_i h3 hp.2)

lemma quadratic {a b t r : ℝ} (ha : 0 ≤ a) (hr : a ≤ r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : 0 ≤ r-a-b/4 ∨ 0 ≤ 4*r*b-(a+b)^2) :
    a*t+b*t*(1-t) ≤ r := by
  rcases le_or_gt b 0 with h0|h0
  · linarith only [mul_le_mul_of_nonneg_left ht.2 ha,hr,
      mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  rcases h with h1|h1
  · linarith only [h1,mul_nonneg h0.le (sq_nonneg (2*t-1)),mul_le_mul_of_nonneg_left ht.2 ha]
  · apply le_of_mul_le_mul_left _ h0
    linarith only [h1,sq_nonneg (2*b*t-(a+b))]

lemma ends {p u t : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : u=lo ∨ u=hi)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A p u*t + B p u*t*(1-t) ≤ target*(1-p)^2 := by
  have hq := sub_pos.mpr hp.2
  have h0 := hp.1
  have ha : u ∈ Set.Icc (0:ℝ) (4/25) := by rcases hu with rfl|rfl <;> norm_num [lo,hi]
  have hx : 16*p*(1-p)*u ≤ target := by
    unfold target
    linarith only [mul_le_mul_of_nonneg_right (sq_nonneg (2*p-1)) ha.1,ha.2]
  apply quadratic _ (mul_le_mul_of_nonneg_right hx (sq_nonneg (1-p))) ht
  · rcases cert hp hu with hd|hd
    · exact .inl hd
    · right
      unfold disc A at hd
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
    16*p*(1-p)*u*t*(1-p)^2 + 16*p*(2-p)*u*(p*(1-p)-u)*t*(1-t) ≤ target*(1-p)^2 := by
  let a := 16*p*(1-p)*(1-p)^2*t + 16*p*(2-p)*(p*(1-p)-lo-hi)*t*(1-t)
  let b := 16*p*(2-p)*(lo*hi+1/10000)*t*(1-t)
  have h1 : a*lo+b ≤ target*(1-p)^2 := by
    have h := ends (u:=lo) hp (.inl rfl) ht
    unfold a b
    unfold A B at h
    linarith only [h]
  have h2 : a*hi+b ≤ target*(1-p)^2 := by
    have h := ends (u:=hi) hp (.inr rfl) ht
    unfold a b
    unfold A B at h
    linarith only [h]
  have h3 : u*(p*(1-p)-u) ≤ (p*(1-p)-lo-hi)*u + lo*hi + 1/10000 := by
    unfold lo hi
    linarith only [sq_nonneg (u-(9/64+4/25)/2)]
  have h4 := between hu h1 h2
  unfold a b at h4
  have h0 := hp.1
  have hq : 0 < 2-p := by linarith [hp.2]
  have hm := ht.1
  have hr := sub_nonneg.mpr ht.2
  linarith only [h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16*p*(2-p)*t*(1-t) by positivity)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Four
