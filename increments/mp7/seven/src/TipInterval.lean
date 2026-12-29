import TipPair

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {x y s w : ℝ}

def score (x y : ℝ) := x*y*(1-x*y+x*(1-y)^2/(1-x))
def base : ℝ := 6191442904430897288/(10:ℝ)^19

lemma bridge (ht : Admissible t) (S : Booking r t p b x y s) :
    base<57/20*score x y := by
  have hx := sub_pos.mpr S.xpos.2
  have hs := sub_pos.mpr ((mul_le_of_le_one_right S.xpos.1.le S.range.2).trans_lt S.xpos.2)
  apply lt_of_mul_lt_mul_right _ hs.le
  have hh : J x y s≤(1-x*s)*(1-x*y+x*(1-y)^2/(1-x)) := by
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc (1-x*s),add_mul,div_mul_cancel₀ _ hx.ne']
    unfold J dark off span
    linarith only [mul_nonneg (mul_nonneg S.xpos.1.le (sq_nonneg (1-y)))
      (sub_nonneg.mpr S.range.2)]
  have hl := mul_lt_mul_of_pos_right necessary_product hs
  unfold base score
  linarith only [hl,trade ht S,mul_le_mul_of_nonneg_left hh (mul_pos S.xpos.1 S.ypos.1).le]

lemma from_game (H : Live p t r b) (ht : Least p t (value 7) w) :
    base<57/20*score (prob (p r.d) b) (prob (p r.f) b) := by
  obtain ⟨_,ht',h'⟩ := H.replace ht
  obtain ⟨_,S⟩ := (entries ht.admissible h' ht').booking (h'.strict ht')
  exact bridge ht.admissible S

lemma single (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hh : base<57/20*score x y) : 319/1000<x := by
  by_contra! hu
  have h1 : x*y*(1-y)≤(1-x)*(1-x-x*y) := by
    have h2 : 1/2≤1-x := by linarith
    have h3 : 1/3≤1-x-x*y := by linarith only [hu,mul_le_of_le_one_right hx.1.le hy.2.le]
    linarith only [mul_le_mul h2 h3 (by norm_num) (by linarith),
      mul_nonneg hx.1.le (sq_nonneg (2*y-1)),hu]
  have h2 : score x y ≤ x*(1-x) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hx.2)
    unfold score
    rw [mul_assoc (x*y),add_mul,div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne']
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hx.1 (sub_pos.mpr hy.2)).le]
  unfold base at hh
  linarith only [hh,h2,mul_nonneg (sub_nonneg.mpr hu) (show 0≤1-319/1000-x by linarith)]

lemma envelope (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1) (ho : x≤y) :
    score x y≤x*y*(1+x-2*(x*y)) := by
  have ht : x*(1-y)^2/(1-x)≤x*(1-y) := by
    rw [div_le_iff₀ (sub_pos.mpr hx.2)]
    linarith only [mul_nonneg (mul_pos hx.1 (sub_pos.mpr hy.2)).le (sub_nonneg.mpr ho)]
  unfold score
  exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (mul_pos hx.1 hy.1).le

lemma product_bounds (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (ho : x≤y) (hh : base<57/20*score x y) :
    209/1000<x*y ∧ x*y<821/1000 := by
  have ht := mul_le_mul_of_nonneg_left ho hx.1.le
  have hu := envelope hx hy ho
  have hp := (mul_pos hx.1 hy.1).le
  unfold base at hh
  constructor
  · by_contra! hl
    have h1 : 9/10*x≤81/400+x*y := by linarith only [ht,sq_nonneg (x-9/20)]
    have h2 := mul_nonneg (sub_nonneg.mpr hl)
      (show 0≤49/40-8/9*(209/1000+x*y) by linarith only [hl])
    linarith only [hh,hu,h2,mul_le_mul_of_nonneg_left h1 hp]
  by_contra! hl
  have h1 : 9/5*x≤81/100+x*y := by linarith only [ht,sq_nonneg (x-9/10)]
  have h2 := mul_nonneg (sub_nonneg.mpr hl)
    (show 0≤13/9*(821/1000+x*y)-29/20 by linarith only [hl])
  linarith only [hh,hu,h2,mul_le_mul_of_nonneg_left h1 hp]

lemma small_product (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hh : base<57/20*score x y) (hu : x*y≤31/100) : y<431/500 := by
  by_contra! hn
  have h0 : x≤155/431 := by linarith only [hu,mul_le_mul_of_nonneg_left hn hx.1.le]
  have h1 : x/(1-x)≤155/276 := by rw [div_le_iff₀ (sub_pos.mpr hx.2)];linarith only [h0]
  have h2 : (1-y)^2≤(69/500:ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (by linarith only [hn]) 2
  have h3 : x*(1-y)^2/(1-x)≤155/276*(69/500:ℝ)^2 := by
    rw [mul_div_right_comm]
    exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hx.1 hy.1).le
  unfold score base at hh
  linarith only [hh,h4,hu,mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤1-31/100-x*y by linarith only [hu])]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair
