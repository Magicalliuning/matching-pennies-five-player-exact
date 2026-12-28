import TriForcedLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b : Bool} {X Y : Kernel}

def part (B U V x y z : ℝ) := (1-x*y)*B-x*(1-y)*z*U-y*(1-x)*z*V
def price (x y : ℝ) := 1-x*y*(3-x-y)

lemma Frame.pinned (hc : Frame r b t X Y) (ht : Least p t (value 7) w)
    {a : Axis} (ha : a ∈ live p) (hi : a ∈ internal r.team) (hf : Forces t p a b) :
    part (back t p b r.teamᶜ) (crossPay t p b r.teamᶜ X) (crossPay t p b r.teamᶜ Y)
      (prob (pin p a (!b) r.d) b) (prob (pin p a (!b) r.f) b)
      (prob (pin p a (!b) r.e) b) = value 7/(1-side w b) := by
  have h1 := Independent.outside t (!b) r
  have h2 := (outer_ignore hc.left).mul h1
  have h3 := (outer_ignore hc.right).mul h1
  have he := hc.minus (pin p a (!b))
  dsimp only at he
  unfold back crossPay Soft.pay at he
  rw [force_pinned ht ha hf,pin_relabel _ _ _ _ (h1 _ hi),
    pin_relabel _ _ _ _ (h2 _ hi),pin_relabel _ _ _ _ (h3 _ hi)] at he
  exact he.symm

lemma Frame.pins (hc : Frame r b t X Y) (hr : Full r b p t) (ht : Least p t (value 7) w) :
    let x := prob (p r.d) b
    let y := prob (p r.f) b
    let z := prob (p r.e) b
    let B := back t p b r.teamᶜ
    z*crossPay t p b r.teamᶜ X=y*B ∧ z*crossPay t p b r.teamᶜ Y=x*B ∧
      (1-x*y)*B=value 7/(1-side w b) := by
  have hd := hc.pinned ht hr.ld r.in_team.1 hr.fd
  have he := hc.pinned ht hr.le r.in_team.2.1 hr.fe
  have hf := hc.pinned ht hr.lf r.in_team.2.2 hr.ff
  have hu (d : Axis) : prob (pin p d (!b) d) b=0 := by cases b <;> simp [pin,prob]
  have hn {d e : Axis} (h : e≠d) : prob (pin p d (!b) e) b = prob (p e) b := by simp [pin,h]
  obtain ⟨hde,hef,hfd⟩ := r.distinct
  simp only [part,hu,hn hde,hn hde.symm,hn hef,hn hef.symm,hn hfd,hn hfd.symm,
    zero_mul,mul_zero,sub_zero,one_mul,mul_one] at hd he hf
  refine ⟨?_,?_,he⟩
  · apply mul_left_cancel₀ (prob_live hr.ld b).1.ne'; linarith only [he,hf]
  apply mul_left_cancel₀ (prob_live hr.lf b).1.ne'; linarith only [he,hd]

lemma Frame.dark (hc : Frame r b t X Y) (hr : Full r b p t) (ht : Least p t (value 7) w) :
    value 7 = price (prob (p r.d) b) (prob (p r.f) b)*back t p b r.teamᶜ := by
  have he : winMass t (!b) p=value 7 := by cases b;exact ht.balancedH;exact ht.balancedT
  obtain ⟨h1,h2,_⟩ := hc.pins hr ht
  rw [hc.minus] at he
  unfold price
  linarith only [he,congrArg (fun t => prob (p r.d) b*(1-prob (p r.f) b)*t) h1,
    congrArg (fun t => prob (p r.f) b*(1-prob (p r.d) b)*t) h2]

lemma Frame.sides (hc : Frame r b t X Y) (hr : Full r b p t) (ht : Least p t (value 7) w) :
    prob (p r.d) b ≤ prob (p r.e) b ∧ prob (p r.f) b ≤ prob (p r.e) b := by
  obtain ⟨h1,h2,_⟩ := hc.pins hr ht
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have hB : 0 < back t p b r.teamᶜ := lt_of_lt_of_le
    (hv.trans_eq (show value 7=winMass t (!b) p by
      cases b;exact ht.balancedH.symm;exact ht.balancedT.symm))
    (avg_mono p (win_le_raw t (!b) _))
  have hh {g : Kernel} (hg : gentle b g) : crossPay t p b r.teamᶜ g ≤ back t p b r.teamᶜ :=
    avg_mono p (fun z => mul_le_of_le_one_left (raw_nn _ _ _ z) (hg.range z).2)
  refine ⟨le_of_mul_le_mul_right ?_ hB,le_of_mul_le_mul_right ?_ hB⟩
  · rw [←h2];exact mul_le_mul_of_nonneg_left (hh hc.gy) (prob_nonneg _ _)
  rw [←h1];exact mul_le_mul_of_nonneg_left (hh hc.gx) (prob_nonneg _ _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
