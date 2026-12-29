import Impact
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
open Tilt Wedge
noncomputable section

def cap : ℝ := 2070721/16000000
def poly (x : ℝ) := x*(1-x)^2
lemma cap_pos : 0 < cap := by norm_num [cap]
lemma cap_eighth : 1/8 < cap := by norm_num [cap]

variable {x a u : ℝ}

lemma poly_gap (hx : 0 ≤ x) (hr : x < 1/2) :
    x*(poly x-cap) ≤ (2/5)*cap*(4*cap-x) := by
  rw [←sub_nonneg]
  rcases lt_or_ge x (1/4) with h|h
  · obtain ⟨y,hy,he⟩ := rescale hx h
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (3/8) with h'|h'
  · obtain ⟨y,hy,he⟩ := rescale h h'
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (21/50) with ht|ht
  · obtain ⟨y,hy,he⟩ := rescale h' ht
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (7/16) with h''|h''
  · obtain ⟨y,hy,he⟩ := rescale ht h''
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  obtain ⟨y,hy,he⟩ := rescale h'' hr
  rw [he];unfold poly cap;field_simp;ring_nf;positivity

lemma poly_discount (hx : 0 ≤ x) (hr : x < 1/2) :
    2*(poly x-cap) ≤ (1/8)*x := by
  rw [←sub_nonneg]
  rcases lt_or_ge x (1/4) with h|h
  · obtain ⟨y,hy,he⟩ := rescale hx h
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (5/16) with h'|h'
  · obtain ⟨y,hy,he⟩ := rescale h h'
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (3/8) with h''|h''
  · obtain ⟨y,hy,he⟩ := rescale h' h''
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  obtain ⟨y,hy,he⟩ := rescale h'' hr
  rw [he];unfold poly cap;field_simp;ring_nf;positivity

lemma poly_potential (ha : 1/5 ≤ a) (hr : a < 1/2) :
    poly a*(poly a-cap) ≤ cap*(poly a-1/8)*F a := by
  rw [←sub_nonneg]
  rcases lt_or_ge a (7/20) with h|h
  · obtain ⟨y,hy,he⟩ := rescale ha h
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  obtain ⟨y,hy,he⟩ := rescale h hr
  rw [he];unfold poly cap F R;field_simp;ring_nf;positivity

def discount (u : ℝ) := 1-(1/8)/u

lemma amplify_new (_ha : 0 ≤ a) (hr : a < 1/2) (hc : cap < u) (hu : u ≤ poly a) :
    u ≤ cap*(1+discount u*F a) := by
  have h0 := cap_pos.trans hc
  have h1 : 1/5 ≤ a := by
    by_contra! he
    have hl : 0 ≤ 16/25-9*a/5+a^2 := by linarith only [he,sq_nonneg a]
    unfold poly at hu
    linarith only [hc,hu,mul_nonneg (sub_nonneg.mpr he.le) hl,
      show cap=2070721/16000000 by rfl]
  have h2 : u*(u-cap) ≤ cap*(u-1/8)*F a := by
    rcases le_total u (cap*F a) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ u-1/8 by linarith [cap_eighth]),
        mul_le_mul_of_nonneg_left cap_eighth.le h0.le]
    have hh : 0 ≤ poly a+u-cap-cap*F a := by linarith
    linarith only [poly_potential h1 hr,mul_nonneg (sub_nonneg.mpr hu) hh]
  unfold discount
  field_simp
  linarith only [h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Overlap
