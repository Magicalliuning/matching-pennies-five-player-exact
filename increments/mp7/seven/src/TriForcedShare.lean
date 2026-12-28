import TriForcedPins
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b : Bool} {X Y : Kernel}
  {x y z A B C v : ℝ}

def shared (x y z : ℝ) := z*(z-x*y)
def share (x y z : ℝ) := x*y*(1+z-x-y)

lemma wedge_discharge (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hd : Pool.shade B C z (x*y/z) ≤ price x y*B) :
    share x y z*B ≤ shared x y z*C := by
  have h0 := hz.1
  have he : Pool.shade B C z (x*y/z) =
      (1-x*y*(2-z))*B-z*(z-x*y)*C := by
    unfold Pool.shade
    field_simp
  rw [he] at hd
  unfold price at hd
  unfold share shared
  linarith only [hd]

theorem Frame.share_bound (hc : Frame r b t X Y) (hr : Full r b p t)
    (ht : Least p t (value 7) w) :
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    let z := prob (p r.e) b
    share x y z*back t p b r.teamᶜ ≤ shared x y z*crossPay t p b r.teamᶜ (pair X Y) := by
  have h0 : ∀ u, pair X Y u ∈ Set.Icc (0:ℝ) 1 := fun u =>
    ⟨mul_nonneg (hc.gx.range u).1 (hc.gy.range u).1,
      mul_le_one₀ (hc.gx.range u).2 (hc.gy.range u).1 (hc.gy.range u).2⟩
  have hu : Uses (internal r.teamᶜ)ᶜ (pair X Y) := by
    intro u v he
    rw [pair,pair,hc.private.1 _ _ he,hc.private.2 _ _ he]
  let x := prob (p r.d) b
  let y := prob (p r.f) b
  let z := prob (p r.e) b
  have hx : x ∈ Set.Ioo (0:ℝ) 1 := prob_live hr.ld _
  have hy : y ∈ Set.Ioo (0:ℝ) 1 := prob_live hr.lf _
  have hz : z ∈ Set.Ioo (0:ℝ) 1 := prob_live hr.le _
  have he : x*y/z ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_pos hx.1 hy.1).le hz.1.le,(div_lt_one hz.1).mpr
      ((mul_lt_of_lt_one_left hy.1 hx.2).trans_le (hc.sides hr ht).2)⟩
  have hv : z^2*(x*y/z)*Soft.pay t p b r.teamᶜ (pair X Y)=value 7 := by
    have h1 : winMass t b p=value 7 := by cases b;exact ht.balancedT;exact ht.balancedH
    rw [hc.plus] at h1
    change x*y*z*Soft.pay t p b r.teamᶜ (pair X Y)=_ at h1
    rw [←h1]
    have hz0 := hz.1
    field_simp
  have hd := Pool.wing_tight r t b p h0 hu ⟨hz.1.le,hz.2.le⟩ he hv
  rw [hc.dark hr ht] at hd
  exact wedge_discharge hz hd

lemma strong_floor (hx : 0 < x) (hz : 0 < z) (hs : x*y<z)
    (hB : 0 < B) (h0 : share x y z*B ≤ shared x y z*C)
    {m A : ℝ} (h1 : C ≤ m*A) (h2 : z*A=x*B) :
    1-(1-y)*(z-y)/(z-x*y) ≤ m := by
  have hp := sub_pos.mpr hs
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hz.le hp.le)
  unfold share shared at h0
  rw [sub_le_comm,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (mul_pos hx hB)
  linarith only [h0,h3,congrArg (fun a => (z-x*y)*m*a) h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
