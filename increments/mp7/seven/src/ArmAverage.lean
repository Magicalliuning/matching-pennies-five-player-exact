import ArmVariance

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s m U V D B T f z : ℝ}

def slack (T B : ℝ) := T-B^2
def offset (T B m U : ℝ) := 2*T*m-2*B*U-slack T B
def budget (T B U : ℝ) := (slack T B)^2 + 4*slack T B*U*(B-U)

lemma complete (hT : 0≤T) (h : (U-m*B)^2 ≤ (T-B^2)*m*(1-m)) :
    (offset T B m U)^2 ≤ budget T B U := by
  unfold offset budget slack
  linarith only [mul_le_mul_of_nonneg_left h hT]

lemma combine {u₁ u₀ v₁ v₀ h₁ h₀ : ℝ} (hz : z∈Set.Icc (0:ℝ) 1)
    (hv : 0≤v₁) (hw : 0≤v₀) (h1 : u₁^2≤h₁) (h0 : u₀^2≤h₀) :
    (linear (u₁*v₁) (u₀*v₀) z)^2 ≤ linear v₁ v₀ z*linear (h₁*v₁) (h₀*v₀) z := by
  have ha := mul_nonneg hz.1 hv
  have hb := mul_nonneg (sub_nonneg.mpr hz.2) hw
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h0 hb)) (add_nonneg ha hb)
  unfold linear
  linarith only [hh,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u₁-u₀))]

def moment (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  Channel.gauge p r b (fun c => u r t p b c*v r t p b c)

def Weighted (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (x y : ℝ) :=
  let T := rest t p (!b) r.team ^ 4
  let B := back t p b r.teamᶜ
  let V := Channel.gauge p r b (v r t p b)
  let f := Solo.floor x y
  ((f-1+B)*V ≤ moment r t p b) ∧
  (max 0 ((2*T*f-slack T B)*V-2*B*moment r t p b))^2 ≤
    V*Channel.gauge p r b (fun c => budget T B (u r t p b c)*v r t p b c)

lemma point (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    let B := back t p b r.teamᶜ
    let T := rest t p (!b) r.team^4
    let m := avg p (Channel.L r t b c)
    let U := u r t p b c
    let V := v r t p b c
    0≤V ∧ jointPay r t p b c≤m*V ∧ m-1+B≤U ∧
      (offset T B m U)^2≤budget T B U := by
  have H := mode r ht b c
  refine ⟨avg_nonneg (fun z => mul_nonneg (H.gy.range z).1 (raw_nn _ _ _ z)) _,
    conditional H.gx (fun z => (H.gy.range z).1) (raw_falls ht _ _) H.left H.right H.disjoint p,
    ?_,complete (by positivity) (variance r p t b H.gx.1 H.private.1 rfl rfl rfl)⟩
  unfold u crossPay Soft.pay back
  rw [←avg_one p,←avg_sub,←avg_add]
  apply avg_mono
  intro z
  have hu : raw t (!b) r.teamᶜ z≤1 := Finset.prod_le_one
    (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
  have hl : Channel.L r t b c z≤1 := (H.gx.range z).2
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem weighted (ht : Admissible t) (S : Booking r t p b x y s) :
    Weighted r t p b x y := by
  let m (c : Bool) := avg p (Channel.L r t b c)
  let U := u r t p b
  let V := v r t p b
  let T := rest t p (!b) r.team^4
  let B := back t p b r.teamᶜ
  let W := Channel.gauge p r b V
  let f := Solo.floor x y
  have h (c : Bool) : 0≤V c ∧ jointPay r t p b c≤m c*V c ∧
      m c-1+B≤U c ∧ (offset T B (m c) (U c))^2≤budget T B (U c) :=
    point r ht p b c
  have hg : f*W≤Channel.gauge p r b (fun c => m c*V c) := by
    apply le_trans _ (gauge_lower (fun c => (h c).2.1) p r b)
    refine le_trans ?_ S.joint
    unfold f W V
    rw [floor_eq S.xpos S.ypos,S.dull]
    exact le_of_eq (by ring)
  have hu : Channel.gauge p r b (fun c => (m c-1+B)*V c)≤moment r t p b :=
    gauge_lower (fun c => mul_le_mul_of_nonneg_right (h c).2.2.1 (h c).1) p r b
  have hl : (f-1+B)*W ≤ moment r t p b := by
    apply le_trans _ hu
    unfold W Channel.gauge linear at hg ⊢
    linarith only [hg]
  let X := Channel.gauge p r b (fun c => offset T B (m c) (U c)*V c)
  have hs : (2*T*f-slack T B)*W-2*B*moment r t p b ≤ X := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0≤T by unfold T; positivity)
    change _-2*B*Channel.gauge p r b (fun c => U c*V c) ≤ X
    unfold W Channel.gauge linear at hh
    unfold X offset W Channel.gauge linear
    linarith only [hh]
  have he : X^2 ≤ W*Channel.gauge p r b (fun c => budget T B (U c)*V c) :=
    combine (prob_range _ _) (h b).1 (h (!b)).1 (h b).2.2.2 (h (!b)).2.2.2
  refine ⟨hl,le_trans ?_ he⟩
  rcases le_total ((2*T*f-slack T B)*W-2*B*moment r t p b) 0 with hh|hh
  · rw [max_eq_left hh,zero_pow (by decide : 2≠0)]
    exact sq_nonneg _
  rw [max_eq_right hh]
  exact pow_le_pow_left₀ hh hs 2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.ArmVariance
