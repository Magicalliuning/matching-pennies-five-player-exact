import TwoHighOptions
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

def Limit (x y s z m n : ℝ) := price x y s z*(m*n) ≤ 9*denom x y s*(1-z)^2
structure System (x y s z l m n : ℝ) : Prop where
  range : Range x y s
  hz : z∈Set.Icc (0:ℝ) (x*s)
  hl : l∈Set.Icc (0:ℝ) 1
  hm : m∈Set.Ioc (0:ℝ) 1
  hn : n∈Set.Ioc (0:ℝ) 1
  hv : denom x y s*value 7=front x y s*m*l^2
  hw : value 7=J x y s*n*(1-l)^2
  cap : Limit x y s z m n

lemma Range.positive (h : Range x y s) : 0<denom x y s := by
  unfold denom
  linarith only [mul_pos h.hx.1 (sub_pos.mpr h.hy.2),mul_pos h.hy.1 (sub_pos.mpr h.hx.2),
    mul_le_of_le_one_right (mul_pos h.hx.1 h.hy.1).le h.hs.2]

lemma Range.under (h : Range x y s) : meanNum x y s ≤ denom x y s := by
  unfold meanNum denom theta
  linarith only [mul_nonneg h.hx.1.le (sq_nonneg (1-y)),
    mul_nonneg h.hy.1.le (sq_nonneg (1-x)),
    mul_nonneg (mul_nonneg (mul_pos h.hx.1 h.hy.1).le (sub_nonneg.mpr h.hs.2))
      (show 0≤2-x-y by linarith only [h.hx.2,h.hy.2])]

def Saturated (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :=
  u r t p b b=back t p b r.teamᶜ ∧ v r t p b b=back t p b r.teamᶜ

lemma mean_link (H : Booking r t p b x y s) (e : Entries r t p b x y w)
    (hc : Saturated r t p b) :
    denom x y s*averageT r t p b=meanNum x y s*a r t p b b := by
  have he := H.axis_one e b
  rw [hc.1,hc.2] at he
  unfold denom meanNum
  apply mul_right_cancel₀ H.bpos.ne'
  linarith only [he]

lemma gate_range (H : Booking r t p b x y s) (e : Entries r t p b x y w)
    (hc : Saturated r t p b) : prob (p r.e) b∈Set.Icc (0:ℝ) (x*s) := by
  have hv : 0≤v r t p b (!b) := avg_nonneg
    (fun z => mul_nonneg ((mode r e.adm b (!b)).gy.range z).1 (raw_nn _ _ _ z)) _
  have he := H.dull
  unfold Channel.gauge linear at he
  rw [hc.2] at he
  refine ⟨prob_nonneg _ _,le_of_mul_le_mul_right ?_ H.bpos⟩
  linarith only [he,mul_nonneg (sub_nonneg.mpr (prob_range (p r.e) b).2) hv]

lemma transfer (H : Booking r t p b x y s) (e : Entries r t p b x y w)
    (hc : Saturated r t p b) :
    let z := prob (p r.e) b
    let l := rest t p b r.team
    price x y s z*(a r t p b b*back t p b r.teamᶜ) ≤
      9*denom x y s*(1-z)^2*(l^2*(1-l)^2) := by
  let z := prob (p r.e) b
  let l := rest t p b r.team
  let A := a r t p b b
  let B := back t p b r.teamᶜ
  have h1 : (3*denom x y s+5*meanNum x y s-8*denom x y s*z)*A=
      denom x y s*(1-z)*(3*A+5*a r t p b (!b)) := by
    have hf := mean_link H e hc
    unfold averageT Channel.gauge linear at hf
    unfold A z
    linarith only [hf]
  have h2 : (3-(x+y)*s-z)*B=(1-z)*(3*B-u r t p b (!b)-v r t p b (!b)) := by
    have hi := H.bright
    have hj := H.dull
    unfold Channel.gauge linear at hi hj
    rw [hc.1] at hi
    rw [hc.2] at hj
    unfold B z
    linarith only [hi,hj]
  have hd : 0<denom x y s := by
    unfold denom
    linarith only [mul_pos H.xpos.1 (sub_pos.mpr H.ypos.2),mul_pos H.ypos.1 (sub_pos.mpr H.xpos.2),
      mul_le_of_le_one_right (mul_pos H.xpos.1 H.ypos.1).le H.range.2]
  change price x y s z*(A*B)≤9*denom x y s*(1-z)^2*(l^2*(1-l)^2)
  rw [price,←mul_mul_mul_comm,h1,h2]
  have h3 := mul_le_mul_of_nonneg_left (charge r e.adm p b)
    (mul_nonneg hd.le (sq_nonneg (1-z)))
  unfold A B l
  linarith only [h3]

lemma unit_factor {A l : ℝ} (hA : 0<A) (ha : A≤l^2) :
    ∃ m, m∈Set.Ioc (0:ℝ) 1 ∧ A=m*l^2 := by
  have hl := hA.trans_le ha
  exact ⟨_,⟨div_pos hA hl,(div_le_one hl).mpr ha⟩,(div_mul_cancel₀ _ hl.ne').symm⟩



theorem system_of (H : Booking r t p b x y s) (e : Entries r t p b x y w)
    (hc : Saturated r t p b) (ho : x≤y) (he : averageT r t p b < a r t p b b) :
    ∃ z l m n, System x y s z l m n := by
  have h0 := H.apos.trans he
  have h1 := (a_less r e.adm p b b).trans (raw_less r t p b)
  have h2 := raw_less r t p (!b)
  rw [rest_flip _ _ _ r.team_card] at h2
  obtain ⟨m,hm,ha⟩ := unit_factor h0 h1
  obtain ⟨n,hn,hb⟩ := unit_factor H.bpos h2
  have hl := rest_nn t p (!b) r.team
  rw [rest_flip _ _ _ r.team_card] at hl
  refine ⟨_,_,m,n,⟨H.xpos,H.ypos,H.range,ho⟩,gate_range H e hc,
    ⟨rest_nn _ _ _ _,sub_nonneg.mp hl⟩,hm,hn,?_,?_,?_⟩
  · have hl := mean_link H e hc
    rw [ha] at hl
    rw [H.front,front]
    linarith only [congrArg (fun a => x*y*a) hl]
  · rw [H.back,hb,J,←mul_assoc (dark _ _ _)]
  have hh := transfer H e hc
  dsimp only at hh
  rw [ha,hb] at hh
  unfold Limit
  apply le_of_mul_le_mul_right _ (mul_pos (h0.trans_le h1) (H.bpos.trans_le h2))
  linarith only [hh]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
