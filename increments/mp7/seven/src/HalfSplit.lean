import HalfMultiply

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open Tilt
noncomputable section
variable {x y a b L D u p q w k g t : ℝ}

lemma Leg.keep (h : Leg a u p w) (hu : Range u) : p≤w :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.bounds.2)
    (sub_nonneg.mpr h.unit.2))) h.simple

lemma one (a u : ℝ) : Leg a u 1 1 := by
  refine ⟨⟨zero_le_one,le_rfl⟩,?_,?_,?_⟩ <;> norm_num [F,R]

lemma merge (h : Sep x y a b) (hl : x≤y) (hm : 1/3≤a) (ha : a<1/2)
    (hL : a*L=x^2) (hd : b*D=y^2) (hD : 0<D) (hU : D≤(1-x)^2)
    (hu : Range (L*D)) (hu' : L*D≤poly a)
    (hp : Leg a (L*D) p w) (hq : Leg a (L*D) q k) (hord : p≤q)
    (ht : t∈Set.Icc (0:ℝ) 1) (he : a=p*q*t)
    (hx : x≤p*q*(1-y)+(1+p)/8)
    (hg : t*(1+discount (L*D)*F t+extra (1-t)*(1-t))≤g) :
    a*(8*(L*D))≤w*k*g := by
  have hf := (show (0:ℝ)≤1/3 by norm_num).trans hm
  have hr := sub_nonneg.mpr ht.2
  have hc := mul_nonneg (extra_nn (1-t)) hr
  have hw := mul_nonneg (hp.nn hu) (hq.nn hu)
  rcases le_or_gt (1/40) (1-t) with hbig|hsmall
  · have h1 := combine hp.unit hq.unit hu le_rfl le_rfl
      (by simpa using hp.tilt : p*(1+discount (L*D)*F p+0)≤w)
      (by simpa using hq.tilt : q*(1+discount (L*D)*F q+0)≤k)
    have h2 : p*q∈Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hp.unit.1 hq.unit.1,
      mul_le_one₀ hp.unit.2 hq.unit.1 hq.unit.2⟩
    have h3 := combine h2 ht hu (by norm_num : (0:ℝ)≤0) hc (k:=g) (w:=w*k)
      (by simpa only [add_zero] using h1) hg
    rw [←he,add_zero] at h3
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hf) h3
    linarith only [right_gain hm ha hu.lo hu',bonus hbig]
  let z := Real.sqrt (p*q)
  have hz : 0≤z := Real.sqrt_nonneg _
  have hz2 : z^2=p*q := Real.sq_sqrt (mul_nonneg hp.unit.1 hq.unit.1)
  have hpz : p≤z := Real.le_sqrt_of_sq_le
    (by rw [sq];exact mul_le_mul_of_nonneg_left hord hp.unit.1)
  have h1 := near_gain h hl hm ha hL hd hD hU hu hz ⟨hr,hsmall.le⟩
    (by rw [hz2,sub_sub_cancel,he]) (by rw [hz2];linarith only [hx,hpz])
  have h2 := secant hp hq hu hz hz2
  have h3 := mul_le_mul (hp.keep hu) (hq.keep hu) hq.unit.1 (hp.nn hu)
  have h4 := mul_le_mul_of_nonneg_left (mul_nonneg hu.fee.1 (F_nn ht)) ht.1
  have h5 : t*(1+extra (1-t)*(1-t))≤g := by linarith only [hg,h4]
  apply le_trans (mul_le_mul_of_nonneg_left h1 hf)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h2 ht.1,
    mul_le_mul_of_nonneg_right h3 (mul_nonneg ht.1 hc),mul_le_mul_of_nonneg_left h5 hw]

lemma small_product {S : Team} {f g : Player → ℝ} (hu : Range u)
    (h : ∀ j∈S, Leg a u (f j) (g j)) (ha : a≤1/2)
    (ht : ∀ j∈S, a≤(f j)^3) :
    let t := ∏ j∈S, f j
    t∈Set.Icc (0:ℝ) 1 ∧ t*(1+discount u*F t+extra (1-t)*(1-t))≤∏ j∈S, g j := by
  have hf (j) (hj : j∈S) := (h j hj).unit
  refine ⟨⟨Finset.prod_nonneg (fun j hj => (hf j hj).1),
    Finset.prod_le_one (fun j hj => (hf j hj).1) (fun j hj => (hf j hj).2)⟩,
    tail_product S f g hu (extra_nn _) hf ?_⟩
  intro j hj
  apply (h j hj).tail hu ha (ht j hj)
  apply sub_le_sub_left
  rw [←Finset.mul_prod_erase S f hj]
  exact mul_le_of_le_one_right (hf j hj).1 (Finset.prod_le_one
    (fun l hl => (hf l (Finset.mem_erase.mp hl).2).1)
    (fun l hl => (hf l (Finset.mem_erase.mp hl).2).2))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
