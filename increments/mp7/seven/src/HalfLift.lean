import HalfProduct
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Tilt
open Overlap (Peak Low)
noncomputable section
variable {p : Bias} {t : Tab} {i j : Player} {S T : Team} {s : Bool} {D : ℝ} {v : Player → ℝ}

lemma tight_lift (hp : Peak t p i s v) (ht : Admissible t) (h : Low t p i)
    (hT : T ⊆ nbrs i) (hD : D = ratio t p i s T)
    (hd : 0 < D) (hv : 4*cap < cylinder t p i s T) :
    LocalBound t p (hp.law hd) i (!s) (cap/D) := by
  refine ⟨div_nonneg cap_pos.le hd.le,fun S hS => ?_⟩
  let x := cylinder t p i (!s) S
  let y := cylinder t p i s T
  let a := comparison p i (!s) S
  let a' := comparison (hp.law hd) i (!s) S
  let L := ratio t p i (!s) S
  have hL : a*L=x^2 := ratio_exact t p _ hS
  have hn : 0 ≤ a := (cyl_range t p (!s) hS).1.trans (cyl_range t p (!s) hS).2
  have hq : a ≤ a' := by
    apply Finset.prod_le_prod (fun _ _ => (prob_range _ _).1)
    intro j hj
    rw [inv_prob,inv_prob,hp.at_leg _ (hS hj)]
    exact sub_le_sub_left (adj_range (hp.nn _) (prob_range _ _) hd.le).2 _
  change x^2 ≤ a'*(cap/D)
  rw [←mul_div_assoc,le_div_iff₀ hd,←hL,mul_assoc]
  rcases le_or_gt (L*D) cap with hh|hh
  · exact (mul_le_mul_of_nonneg_left hh hn).trans (mul_le_mul_of_nonneg_right hq cap_pos.le)
  have hs := low_sep h ht hS hT (s:=s) (by rw [←hD];exact hh)
  have hl : x ≤ y := by
    change 4*cap < y at hv
    have he : x+y ≤ 1 := hs.union
    linarith only [he,cap_eighth,hv]
  have he : comparison p i s T * D = y^2 := by rw [hD];exact ratio_exact _ _ _ hT
  have hd' : D ≤ (1-x)^2 := by
    have hb := (lt_trans (show 0 < 4*cap by norm_num [cap]) hv).trans_le hs.hy.2
    apply le_of_mul_le_mul_left _ hb
    linarith only [hs.neg_bound hl,he]
  have hxp := hs.hx.1
  have hL' : L∈Set.Icc (0:ℝ) x := ⟨ratio_nn _ _ _ hS,ratio_le _ _ _ hS⟩
  have hu : Range (L*D) := by
    refine ⟨hh,(mul_le_mul hL'.2 hd' hd.le hxp).trans ?_⟩
    linarith only [mul_nonneg (sq_nonneg (3*x-1))
      (show 0≤4-3*x by linarith only [hs.small hl])]
  let f := fun j => prob (p (spoke i j)) (!s)
  let g := fun j => prob (hp.law hd (spoke i j)) (!s)
  have hf (j) (hj : j∈S) : Leg a (L*D) (f j) (g j) := by
    unfold f g
    rw [inv_prob,inv_prob,hp.at_leg _ (hS hj)]
    exact leg hs hl hL' hd hd' hu (prob_range _ _) (hp.cross ht h hS hj)
      (mass_bound h hS hj s T) (free_cap hp (hS hj))
  have h1 (j) (hj : j∈S) : x≤1/8+f j*(1-y) := by
    unfold f;rw [inv_prob]
    exact mass_bound h hS hj s T
  have h2 (j) (hj : j∈S) (k) (hk : k∈S) (hne : j≠k) :
      x≤f j*f k*(1-y)+(1+f j)/8 := by
    unfold f;rw [inv_prob,inv_prob]
    exact two_impact h ht hS hj hk hne s T
  have hm : a*(8*(L*D)) ≤ a' := product S f g hs hl hL he hd hd' hu rfl hf h1 h2
  unfold cap
  linarith only [hm]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
