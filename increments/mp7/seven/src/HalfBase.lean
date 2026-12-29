import PackThree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open Tilt Wedge
noncomputable section

def cap : ℝ := 1/8
def poly (x : ℝ) := x*(1-x)^2
lemma cap_pos : 0<cap := by norm_num [cap]
lemma cap_eighth : 1/8≤cap := by norm_num [cap]
variable {x a u : ℝ}

lemma poly_gap (hx : 0≤x) (hr : x<3/8) :
    x*(x*(1-x))*(poly x-cap) ≤ (41/100)*cap*(cap-x*(x*(1-x))) := by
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

def discount (u : ℝ) := 8/7*(1-(1/8)/u)

lemma left_only (ha : 19/100≤a) (hr : a<1/3) :
    8*poly a ≤ 8/7*F a := by
  rw [←sub_nonneg]
  obtain ⟨y,hy,he⟩ := rescale ha hr
  rw [he];unfold poly F R;field_simp;ring_nf;positivity

lemma right_slack (ha : 1/3≤a) (hr : a<1/2) :
    poly a*(8*poly a-1-17/1000) ≤ (poly a-1/8)*(8/7*F a) := by
  rw [←sub_nonneg]
  rcases lt_or_ge a (2/5) with h0|h0
  · obtain ⟨y,hy,he⟩ := rescale ha h0
    rw [he];unfold poly F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (21/50) with h1|h1
  · obtain ⟨y,hy,he⟩ := rescale h0 h1
    rw [he];unfold poly F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (17/40) with h2|h2
  · obtain ⟨y,hy,he⟩ := rescale h1 h2
    rw [he];unfold poly F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (43/100) with h3|h3
  · obtain ⟨y,hy,he⟩ := rescale h2 h3
    rw [he];unfold poly F R;field_simp;ring_nf;positivity
  rcases lt_or_ge a (9/20) with h4|h4
  · obtain ⟨y,hy,he⟩ := rescale h3 h4
    rw [he];unfold poly F R;field_simp;ring_nf;positivity
  obtain ⟨y,hy,he⟩ := rescale h4 hr
  rw [he];unfold poly F R;field_simp;ring_nf;positivity

lemma left_gain (_ha : 0≤a) (hr : a<1/3) (hc : cap<u) (hu : u≤poly a) :
    8*u ≤ 1+discount u*F a := by
  have h0 := cap_pos.trans hc
  have h1 : 19/100≤a := by
    by_contra! he
    have hl : 0≤(81/100)^2-(181/100)*a+a^2 := by linarith only [he,sq_nonneg a]
    unfold poly at hu;unfold cap at hc
    linarith only [hc,hu,mul_nonneg (sub_nonneg.mpr he.le) hl]
  have h2 : 8*u≤8/7*F a := by linarith only [left_only h1 hr,hu]
  unfold cap at hc
  unfold discount;field_simp
  linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc.le)]

lemma right_gain (ha : 1/3≤a) (hr : a<1/2) (hc : cap<u) (hu : u≤poly a) :
    8*u ≤ 1+discount u*F a+17/1000 := by
  have h0 := cap_pos.trans hc
  unfold cap at hc
  have h2 : u*(8*u-1-17/1000) ≤ (u-1/8)*(8/7*F a) := by
    rcases le_total (8*u) (8/7*F a) with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc.le),h0]
    rcases le_or_gt (8*u) (1+17/1000) with he|he
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith only [he]))
        (mul_nonneg (sub_nonneg.mpr hc.le)
          (mul_nonneg (by norm_num) (F_nn ⟨by linarith,by linarith⟩)))
    have hh : 0≤8*poly a+8*u-1-17/1000-8/7*F a := by linarith
    linarith only [right_slack ha hr,mul_nonneg (sub_nonneg.mpr hu) hh]
  unfold discount;field_simp
  linarith only [h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
