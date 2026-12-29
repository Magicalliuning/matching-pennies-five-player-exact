import ForkHull
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open Wedge
noncomputable section
namespace Fork

lemma budget {a b x y u v : ℝ}
    (ha' : a ≤ 3/4) (hb' : b ≤ 3/4)
    (hy : 0 ≤ y) (hx' : x ≤ a) (hy' : y ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : a+x ≤ 1+u) (hd : b+y ≤ 1+v) :
    a*b+x*y-7/5*(u*v) ≤ 31/40 := by
  let U := min u (1/2)
  let V := min v (1/2)
  have h1 : a+x ≤ 1+U := by
    unfold U;rw [←min_add_add_left]
    exact le_min hc (by linarith)
  have h2 : b+y ≤ 1+V := by
    unfold V;rw [←min_add_add_left]
    exact le_min hd (by linarith)
  have h3 : U ≤ 1/2 := min_le_right _ _
  have h4 : V ≤ 1/2 := min_le_right _ _
  have h5 : 0 ≤ U := le_min hu (by norm_num)
  have h6 : 0 ≤ V := le_min hv (by norm_num)
  have h7 : a*b+x*y ≤ 3/4*b+(1/4+U)*y := by
    linarith only [mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hy'),
      mul_le_mul_of_nonneg_right h1 hy]
  have h8 : 3/4*b+(1/4+U)*y ≤ 3/4*(3/4)+(1/4+U)*(1/4+V) := by
    linarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr h3),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1/4+U by positivity)]
  have h9 : U*V ≤ u*v := mul_le_mul (min_le_left _ _) (min_le_left _ _) h6 hu
  linarith only [h7,h8,h9,h3,h4,mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

end Fork

namespace Wedge.Signal
variable (s k : Signal)

lemma width_both (hs : s.Active) (hk : k.Active) :
    s.width*k.width*(s.take*k.take+1-(2-s.p*k.p)*s.cut*k.cut) ≤ 31/40 := by
  have hh := Fork.budget (s.width_bound hs) (k.width_bound hk)
    (mul_nonneg k.width_nn k.take_nn)
    (mul_le_of_le_one_right s.width_nn (s.take_le hs))
    (mul_le_of_le_one_right k.width_nn (k.take_le hk))
    (mul_nonneg (mul_nonneg s.width_nn (Fork.slope_nn s.hp.2)) s.cut_nn)
    (mul_nonneg (mul_nonneg k.width_nn (Fork.slope_nn k.hp.2)) k.cut_nn)
    (by linarith only [s.width_cut hs]) (by linarith only [k.width_cut hk])
  linarith only [hh,mul_le_mul_of_nonneg_right (Fork.slope_pair s.hp k.hp)
    (mul_nonneg (mul_nonneg s.width_nn k.width_nn) (mul_nonneg s.cut_nn k.cut_nn))]

def bill (x y : ℝ) := s.width*k.width*(x/(s.U*k.U)+y/(s.rev.U*k.rev.U))

lemma bill_swap (x y : ℝ) : s.rev.bill k.rev y x = s.bill k x y := by
  rw [bill,bill,s.invol,k.invol,s.width_rev,k.width_rev,add_comm]

lemma bill_comm (x y : ℝ) : k.bill s x y = s.bill k x y := by
  rw [bill,bill,mul_comm k.width,mul_comm k.U,mul_comm k.rev.U]

lemma bill_both (hs : s.Active) (hk : k.Active) :
    s.bill k (s.same*k.same)
      (s.rev.U*k.rev.U-s.c*k.c*(s.p*k.p)*(2-s.p*k.p)) ≤ 31/40 := by
  have h1 := s.rev.u_pos (s.active_rev hs)
  have h2 := k.rev.u_pos (k.active_rev hk)
  refine le_trans (le_of_eq ?_) (s.width_both k hs hk)
  unfold bill take cut
  rw [div_mul_div_comm,sub_div,div_self (mul_pos h1 h2).ne']
  ring

lemma bill_copy (hs : s.Active) (hk : k.Active) :
    s.bill k (s.same*k.U) (s.rev.same*k.rev.U) ≤ 31/40 := by
  unfold bill
  rw [mul_div_mul_right _ _ (k.u_pos hk).ne',
    mul_div_mul_right _ _ (k.rev.u_pos (k.active_rev hk)).ne']
  change s.width*k.width*(s.take+s.rev.take) ≤ _
  rw [mul_right_comm]
  exact (mul_le_mul (s.width_copy hs) (k.width_bound hk) k.width_nn zero_le_one).trans (by norm_num)

lemma bill_one (hs : s.Active) (hk : k.Active) :
    s.bill k (s.U*k.U) 0 ≤ 31/40 := by
  unfold bill
  rw [div_self (mul_pos (s.u_pos hs) (k.u_pos hk)).ne',zero_div,add_zero,mul_one]
  exact (mul_le_mul (s.width_bound hs) (k.width_bound hk) k.width_nn (by norm_num)).trans
    (by norm_num)

lemma bill_bound (hs : s.Active) (hk : k.Active) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : s.bill k x y ≤ 31/40) :
    64*(x*y) ≤ 601/1000 := by
  let a := s.U*k.U
  let b := s.rev.U*k.rev.U
  have ha : 0 < a := mul_pos (s.u_pos hs) (k.u_pos hk)
  have hb : 0 < b := mul_pos (s.rev.u_pos (s.active_rev hs)) (k.rev.u_pos (k.active_rev hk))
  have hz : (s.width*k.width)^2=16*a*b := by
    rw [mul_pow,s.width_sq,k.width_sq]
    unfold g2 a b
    ring
  change s.width*k.width*(x/a+y/b) ≤ _ at hh
  have hu := pow_le_pow_left₀ (mul_nonneg (mul_nonneg s.width_nn k.width_nn)
    (add_nonneg (div_nonneg hx ha.le) (div_nonneg hy hb.le))) hh 2
  rw [mul_pow,hz] at hu
  have hv : 64*(x*y) ≤ 16*a*b*(x/a+y/b)^2 := by
    field_simp
    linarith only [sq_nonneg (x*b-y*a)]
  exact hv.trans (hu.trans (by norm_num))

end Wedge.Signal
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
