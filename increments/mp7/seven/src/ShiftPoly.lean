import PackThree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Shift
open Tilt Wedge
noncomputable section

def cap : ℝ := 3249/25600
def poly (x : ℝ) := x*(1-x)^2
lemma cap_pos : 0<cap := by norm_num [cap]
lemma cap_eighth : 1/8<cap := by norm_num [cap]
variable {x a u : ℝ}

lemma poly_gap (hx : 0≤x) (hr : x<3/8) :
    x*(x*(1-x))*(poly x-cap) ≤ (2/5)*cap*(cap-x*(x*(1-x))) := by
  rw [←sub_nonneg]
  rcases lt_or_ge x (1/4) with h|h
  · obtain ⟨v,hv,he⟩ := rescale hx h
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  rcases lt_or_ge x (1/3) with h'|h'
  · obtain ⟨v,hv,he⟩ := rescale h h'
    rw [he];unfold poly cap;field_simp;ring_nf;positivity
  obtain ⟨v,hv,he⟩ := rescale h' hr
  rw [he];unfold poly cap;field_simp;ring_nf;positivity

lemma discount_sq (hx : 1/8≤x*(1-x)) (hr : x<1/2) :
    (x*(1-x)-1/8)^2≤(x-1/8)*(x*(1-x))^2 := by
  have h0 : 14/100≤x := by
    by_contra! hn
    linarith only [hx,mul_nonneg (sub_nonneg.mpr hn.le)
      (show 0≤1-14/100-x by linarith only [hn])]
  rw [←sub_nonneg]
  rcases lt_or_ge x (1/5) with h|h
  · obtain ⟨v,hv,he⟩ := rescale h0 h
    rw [he];field_simp;ring_nf;positivity
  rcases lt_or_ge x (27/100) with h'|h'
  · obtain ⟨v,hv,he⟩ := rescale h h'
    rw [he];field_simp;ring_nf;positivity
  rcases lt_or_ge x (1/3) with h''|h''
  · obtain ⟨v,hv,he⟩ := rescale h' h''
    rw [he];field_simp;ring_nf;positivity
  obtain ⟨v,hv,he⟩ := rescale h'' hr
  rw [he];field_simp;ring_nf;positivity

lemma poly_potential (ha : 19/100≤a) (hr : a<1/2) :
    poly a*(poly a-cap) ≤ cap*(poly a-1/8)*(8/7*F a) := by
  rw [←sub_nonneg]
  rcases lt_or_ge a (1/4) with h|h
  · obtain ⟨y,hy,he⟩ := rescale ha h
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (7/20) with h'|h'
  · obtain ⟨y,hy,he⟩ := rescale h h'
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (21/50) with h''|h''
  · obtain ⟨y,hy,he⟩ := rescale h' h''
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (43/100) with h3|h3
  · obtain ⟨y,hy,he⟩ := rescale h'' h3
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (11/25) with h4|h4
  · obtain ⟨y,hy,he⟩ := rescale h3 h4
    rw [he];unfold poly cap F R;field_simp;ring_nf;positivity
  obtain ⟨y,hy,he⟩ := rescale h4 hr
  rw [he];unfold poly cap F R;field_simp;ring_nf;positivity

def discount (u : ℝ) := 8/7*(1-(1/8)/u)

lemma amplify_new (_ha : 0≤a) (hr : a<1/2) (hc : cap<u) (hu : u≤poly a) :
    u≤cap*(1+discount u*F a) := by
  have h0 := cap_pos.trans hc
  have h1 : 19/100≤a := by
    by_contra! he
    have hl : 0≤(81/100)^2-(181/100)*a+a^2 := by linarith only [he,sq_nonneg a]
    unfold poly at hu
    linarith only [hc,hu,mul_nonneg (sub_nonneg.mpr he.le) hl,show cap=3249/25600 by rfl]
  have h2 : u*(u-cap)≤cap*(u-1/8)*(8/7*F a) := by
    rcases le_total u (cap*(8/7*F a)) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (show 0≤u-1/8 by linarith [cap_eighth]),
        mul_le_mul_of_nonneg_left cap_eighth.le h0.le]
    have hh : 0≤poly a+u-cap-cap*(8/7*F a) := by linarith
    linarith only [poly_potential h1 hr,mul_nonneg (sub_nonneg.mpr hu) hh]
  unfold discount;field_simp
  linarith only [h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Shift
