import HalfExtra

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open Tilt
noncomputable section
variable {a u p q w k z r c α β x y b L D : ℝ}

lemma combine (hp : p∈Set.Icc (0:ℝ) 1) (hq : q∈Set.Icc (0:ℝ) 1)
    (hu : Range u) (h1 : 0≤α) (h2 : 0≤β)
    (hw : p*(1+discount u*F p+α) ≤ w) (hk : q*(1+discount u*F q+β) ≤ k) :
    p*q*(1+discount u*F (p*q)+α+β) ≤ w*k := by
  have ha := add_nonneg (mul_nonneg hu.fee.1 (F_nn hp)) h1
  have hb := add_nonneg (mul_nonneg hu.fee.1 (F_nn hq)) h2
  have h3 := mul_nonneg hq.1 (show 0≤1+discount u*F q+β by linarith only [hb])
  have h4 := mul_nonneg hp.1 (show 0≤1+discount u*F p+α by linarith only [ha])
  apply le_trans _ (mul_le_mul hw hk h3 (h4.trans hw))
  rw [mul_mul_mul_comm p (1+_+α)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.1 hq.1)
  linarith only [mul_nonneg ha hb,mul_le_mul_of_nonneg_left (F_mul hp hq) hu.fee.1]

lemma tail_product (S : Team) (f g : Player → ℝ) (hu : Range u) (hc : 0≤c)
    (hf : ∀ i∈S, f i∈Set.Icc (0:ℝ) 1)
    (hh : ∀ i∈S, f i*(1+discount u*F (f i)+c*(1-f i))≤g i) :
    let p := ∏ i∈S, f i
    p*(1+discount u*F p+c*(1-p))≤∏ i∈S, g i := by
  induction S using Finset.induction_on with
  | empty => norm_num [F,R]
  | @insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 : ∀ j∈S, f j∈Set.Icc (0:ℝ) 1 := fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    have h3 : (∏ j∈S, f j)∈Set.Icc (0:ℝ) 1 :=
      ⟨Finset.prod_nonneg fun j hj => (h2 j hj).1,
        Finset.prod_le_one (fun j hj => (h2 j hj).1) (fun j hj => (h2 j hj).2)⟩
    have h4 := ih h2 (fun j hj => hh j (Finset.mem_insert_of_mem hj))
    have h5 := combine h1 h3 hu (mul_nonneg hc (sub_nonneg.mpr h1.2))
      (mul_nonneg hc (sub_nonneg.mpr h3.2)) (hh i (Finset.mem_insert_self _ _)) h4
    dsimp only
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    apply le_trans _ h5
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1.1 h3.1)
    linarith only [mul_nonneg hc (mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h3.2))]

lemma secant (hp : Leg a u p w) (hq : Leg a u q k) (hu : Range u)
    (hz : 0≤z) (he : z^2=p*q) :
    p*q*(1+(1-factor u)*(4-9/2*z)) ≤ w*k := by
  have h1 := sub_nonneg.mpr hu.bounds.2
  have h2 := sub_nonneg.mpr hp.unit.2
  have h3 := sub_nonneg.mpr hq.unit.2
  have h4 : 2*z≤p+q := by
    apply le_of_sq_le_sq _ (add_nonneg hp.unit.1 hq.unit.1)
    linarith only [he,sq_nonneg (p-q)]
  have h5 : p*q*(4-9/2*z)≤p+q-2*p*q := by
    rw [←he]
    linarith only [he,h4,mul_nonneg hz (sq_nonneg (3*z-2))]
  apply le_trans _ (mul_le_mul hp.simple hq.simple
    (add_nonneg hq.unit.1 (mul_nonneg h1 h3)) (hp.nn hu))
  linarith only [mul_le_mul_of_nonneg_left h5 h1,
    mul_nonneg (sq_nonneg (1-factor u)) (mul_nonneg h2 h3)]

lemma near_gain (h : Sep x y a b) (hl : x≤y) (hm : 1/3≤a) (ha : a<1/2)
    (hL : a*L=x^2) (hd : b*D=y^2) (hD : 0<D) (hU : D≤(1-x)^2)
    (hu : Range (L*D)) (hz : 0≤z) (hr : r∈Set.Icc (0:ℝ) (1/40))
    (hp : a=z^2*(1-r)) (hxy : x≤z^2*(1-y)+(1+z)/8) :
    8*(L*D)≤1+(1-factor (L*D))*(4-9/2*z)+extra r*r := by
  have hh := near h hl hm ha hL hd hD hU hu.lo hz hr hp hxy
  have h0 : factor (L*D)*(L*D)=1/8 := div_mul_cancel₀ _ (cap_pos.trans hu.lo).ne'
  have h1 : 5*(1-factor (L*D))≤extra r := by
    have ht : 8/9 ≤ factor (L*D) := (le_div_iff₀ (cap_pos.trans hu.lo)).mpr (by linarith only [hh.2])
    linarith only [ht,small_bonus hr.2]
  linarith only [mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hu.bounds.2),
    mul_le_mul_of_nonneg_right h1 hr.1,h0]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
