import GateReset
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

lemma trial (r : Triangle) (ht : Admissible t) (b : Bool) (p : Bias) (l m n : I) :
    let q := route r p l m n
    let x := prob (q r.d) b
    let y := prob (q r.f) b
    let z := prob (q r.e) b
    winMass (Porch.fit r t b) b q=x*y*z*a r t p b b ∧
    winMass (Porch.fit r t b) (!b) q=Porch.part (back t p b r.teamᶜ)
      (u r t p b b) (v r t p b b) x y z := by
  have h := Porch.framing r ht b
  have hl := outer_ignore h.left
  have hr := outer_ignore h.right
  have hb := Independent.outside t (!b) r
  dsimp only
  constructor
  · rw [h.plus,head,Soft.pay,raw_fit]
    unfold pair
    rw [same_mean ((hl.mul hr).mul (Independent.outside t b r)) p]
    rfl
  rw [h.minus]
  unfold back crossPay Soft.pay
  rw [raw_fit,same_mean hb p,same_mean (hl.mul hb) p,same_mean (hr.mul hb) p]
  rfl

theorem Live.test (h : Live p t r b) (ht : Least p t (value 7) w)
    {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k)
    (hv : headScore 2 k (pairBias k)<value 7)
    {z : ℝ} (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hz : z∈Set.Ioo (0:ℝ) 1)
    (hA : value 7 ≤ x*y*z*a r t p b b) :
    Porch.part (back t p b r.teamᶜ) (u r t p b b) (v r t p b b) x y z < value 7 := by
  obtain ⟨l,m,n,hq,hl,hm,hn⟩ := h.install hx hy hz
  have hh := trial r ht.admissible b p l m n
  dsimp only at hh
  rw [hl,hm,hn] at hh
  by_contra! hf
  obtain ⟨z',ht'⟩ := optimal_change ht (Porch.fit_ok r ht.admissible b) hq
    (hA.trans_eq hh.1.symm) (hf.trans_eq hh.2.symm)
  exact hv.not_ge ((h.full ht.admissible hq).bound ht' hk he)

lemma pin_top (h : Least p t (value 7) w) {e : Axis} (he : e∈live p) (b : Bool) :
    value 7 < winMass t b (pin p e b) := by
  cases b
  · have hh := h.axis e he false
    unfold dual linear at hh
    change value 7 < tailPoly (pin p e false) t
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr h.weight.2.le)
    linarith only [hh,mul_lt_mul_of_pos_left (h.sides he).1 h.weight.1]
  exact (h.sides he).2

lemma Live.top (h : Live p t r b) (ht : Least p t (value 7) w) :
    averageT r t p b < a r t p b b := by
  obtain ⟨w',ht',h'⟩ := h.replace ht
  have ha := entries ht.admissible h' ht'
  have hh := pin_top ht' h.flex.1 b
  rw [child_pos r ht.admissible,ha.hA] at hh
  exact lt_of_mul_lt_mul_left hh (mul_pos ha.xv.1 ha.yv.1).le

lemma Booking.rescale (H : Booking r t p b x y s) (e : Entries r t p b x y d)
    {z : ℝ} (hz : z*a r t p b b=averageT r t p b) :
    Porch.part (back t p b r.teamᶜ) (u r t p b b) (v r t p b b) x y z =
      value 7 - (x*y)*(1-s)*(1-z)*back t p b r.teamᶜ := by
  have hh := e.first
  rw [H.midX] at hh
  apply mul_left_cancel₀ (sub_pos.mpr e.dv.2).ne'
  have hw := e.axis b
  unfold Porch.part
  unfold span at hw
  linarith only [congrArg (fun j => z*j) hw,congrArg (fun j => d*(x*y)*j) hz,
    congrArg (fun j => d*j) H.front,hh,congrArg (fun j => z*j) hh]

theorem Live.interval (h : Live p t r b) (ht : Least p t (value 7) w)
    {k : ℝ} (hk : k∈Set.Ioo (0:ℝ) 1) (he : rootEq k)
    (hv : headScore 2 k (pairBias k)<value 7)
    (H : Booking r t p b x y s) (e : Entries r t p b x y d) (ho : x≤y) :
    31/100 < s ∧ s < 1 := by
  refine ⟨H.large e ho,lt_of_le_of_ne H.range.2 ?_⟩
  rintro rfl
  have h0 := h.top ht
  have hp := H.apos.trans h0
  let z := averageT r t p b/a r t p b b
  have hz : z∈Set.Ioo (0:ℝ) 1 := ⟨div_pos H.apos hp,(div_lt_one hp).mpr h0⟩
  have hz' : z*a r t p b b=averageT r t p b := div_mul_cancel₀ _ hp.ne'
  have h1 : value 7≤x*y*z*a r t p b b := by rw [mul_assoc,hz',H.front]
  have hh := h.test ht hk he hv H.xpos H.ypos hz h1
  rw [H.rescale e hz',sub_self,mul_zero,zero_mul,zero_mul,sub_zero] at hh
  exact (lt_irrefl _) hh


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
