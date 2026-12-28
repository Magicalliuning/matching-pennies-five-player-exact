import OfferApply
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {S : Team}
  {F G L R : Kernel} {d e m n D K A X Y B q h k l c a u v : ℝ}

lemma thin_sq (hK : K∈Set.Icc (4/5:ℝ) (6/5)) (hq : q∈Set.Icc (0:ℝ) 1)
    (hD : 0≤D) (h1 : D≤12/5*q) (h2 : D≤4/5*q+(K-4/5)) :
    D^2 ≤ q*K^2 := by
  let t := (5*K-4)/8
  have hm : (12/5*t)^2≤t*K^2 := by
    have hv : (12/5)^2*t≤K^2 := by
      unfold t
      linarith only [mul_nonneg (sub_nonneg.mpr hK.2) (show 0≤12/5-K by linarith only [hK.2])]
    linarith only [mul_le_mul_of_nonneg_right hv (show 0≤t by unfold t;linarith only [hK.1])]
  rcases le_total q t with h|h
  · exact chord (r:=12/5) (s:=0) hq.1 h (by simp) (by simpa using hm) hD (by simpa using h1)
  apply chord h hq.2 _ _ hD h2
  · rw [show 4/5*t+(K-4/5)=12/5*t by unfold t;ring]
    exact hm
  ring_nf;exact le_rfl

lemma thin (p : Bias) (hv : ∀ z, F z∈Set.Icc (4/5:ℝ) (12/5))
    (hq : avg p F≤6/5) : Envelope p F ((avg p F)^2) := by
  have hr : 4/5≤avg p F := (avg_const p (4/5)).symm.trans_le (avg_mono p fun z => (hv z).1)
  intro D hd
  apply thin_sq ⟨hr,hq⟩ (Soft.avg_unit p hd) (avg_nonneg
    (fun z => mul_nonneg (le_trans (by norm_num) (hv z).1) (hd z).1) p)
  · rw [←avg_left]
    exact avg_mono _ fun z => mul_le_mul_of_nonneg_right (hv z).2 (hd z).1
  have he : avg p F-4/5=avg p (fun z => F z-4/5) := by rw [avg_sub,avg_const]
  rw [he,←avg_left,←avg_add]
  apply avg_mono
  intro z
  linarith only [mul_nonneg (sub_nonneg.mpr (hv z).1) (sub_nonneg.mpr (hd z).2)]

def mild (F G L R : Kernel) : Kernel :=
  fun z => 12/5-7/10*(F z+G z)-1/10*(L z+R z)

lemma mild_range (hf : ∀ z, F z∈Set.Icc (0:ℝ) 1) (hg : ∀ z, G z∈Set.Icc (0:ℝ) 1)
    (hl : ∀ z, L z∈Set.Icc (0:ℝ) 1) (hr : ∀ z, R z∈Set.Icc (0:ℝ) 1)
    (z : Roll) : mild F G L R z∈Set.Icc (4/5:ℝ) (12/5) := by
  unfold mild
  constructor
  · linarith only [(hf z).2,(hg z).2,(hl z).2,(hr z).2]
  linarith only [(hf z).1,(hg z).1,(hl z).1,(hr z).1]

def level (r : Triangle) (t : Tab) (p : Bias) (b j : Bool) :=
  (avg p (Channel.L r t b j)+avg p (Channel.R r t b j))/2

lemma level_width (r : Triangle) (ht : Admissible t) (p : Bias) (b j : Bool) :
    width r t p b j ≤ level r t p b j := by
  have hc := Channel.mode r ht b j
  unfold level
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    rw [mul_comm];exact mix_geometric (Soft.avg_unit _ (binary_unit hc.gx.1)).1
      (Soft.avg_unit _ (binary_unit hc.gy.1)).1 (width_sq r ht p b j).le)

lemma level_bound (r : Triangle) (ht : Admissible t) (p : Bias) (b j : Bool) :
    (Channel.u r t p b j+Channel.v r t p b j)/2 ≤ level r t p b j*back t p b r.teamᶜ := by
  have hc := Channel.mode r ht b j
  have hf := negative hc.gx (raw_falls ht r.teamᶜ b) p
  have hg := negative hc.gy (raw_falls ht r.teamᶜ b) p
  unfold Channel.u Channel.v crossPay Soft.pay back level Channel.L Channel.R
  unfold pair at hf hg
  linarith only [hf,hg]

def ratio (a d : ℝ) := 12-7*a-d

lemma mild_pay (r : Triangle) (t : Tab) (p : Bias) (b : Bool)
    (he : Channel.u r t p b b+Channel.v r t p b b=2*h*back t p b r.teamᶜ)
    (hh : Channel.u r t p b (!b)+Channel.v r t p b (!b)=2*k*back t p b r.teamᶜ) :
    5*Soft.pay t p (!b) r.teamᶜ (mild (Channel.L r t b b) (Channel.R r t b b)
       (Channel.L r t b (!b)) (Channel.R r t b (!b)))=ratio h k*back t p b r.teamᶜ := by
  let A := Channel.L r t b b
  let B := Channel.R r t b b
  let U := Channel.L r t b (!b)
  let V := Channel.R r t b (!b)
  let X := raw t (!b) r.teamᶜ
  have hp (z : Roll) : mild A B U V z*X z=12/5*X z-7/10*(A z*X z+B z*X z)-
      1/10*(U z*X z+V z*X z) := by unfold mild;ring
  change 5*avg p (fun z => mild A B U V z*X z)=_
  rw [funext hp,avg_sub,avg_sub,avg_left,avg_left,avg_left,avg_add,avg_add]
  unfold Channel.u Channel.v crossPay Soft.pay back at he hh
  unfold A B U V X ratio back
  linarith only [he,hh]



theorem near_prices (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (hb : 0<back t p b r.teamᶜ)
    (he : Channel.u r t p b b+Channel.v r t p b b=2*h*back t p b r.teamᶜ)
    (hh : Channel.u r t p b (!b)+Channel.v r t p b (!b)=2*k*back t p b r.teamᶜ)
    (h0 : 6/7≤h) (hq : 0≤q) (hr : Channel.a r t p b (!b)=q^2*Channel.a r t p b b) :
    ∃ w d, h≤w ∧ 0≤d ∧
      (50+7*q)*Channel.a r t p b b≤(50*w+7*d)*rest t p b r.team^2 ∧
      ratio h k*back t p b r.teamᶜ≤ratio w d*(1-rest t p b r.team)^2 := by
  let W := mild (Channel.L r t b b) (Channel.R r t b b)
    (Channel.L r t b (!b)) (Channel.R r t b (!b))
  have hi := Channel.mode r ht b b
  have lo := Channel.mode r ht b (!b)
  have hl : h≤level r t p b b := by
    have hu := level_bound r ht p b b
    rw [he] at hu
    apply le_of_mul_le_mul_right _ hb
    linarith only [hu]
  have hf : ∀ z, W z∈Set.Icc (4/5:ℝ) (12/5) :=
    mild_range hi.gx.range hi.gy.range lo.gx.range lo.gy.range
  have hm : avg p W=ratio (level r t p b b) (level r t p b (!b))/5 := by
    unfold W mild
    rw [avg_sub,avg_sub,avg_const,avg_left,avg_left,avg_add,avg_add]
    unfold ratio level
    ring
  have hg := level_width r ht p b (!b)
  have hK : 0≤width r t p b (!b) := Real.sqrt_nonneg _
  have hv : avg p W≤6/5 := by
    rw [hm];unfold ratio
    linarith only [h0,hl,hK,hg]
  have hp : 0≤avg p W := avg_nonneg (fun z => (by norm_num : (0:ℝ)≤4/5).trans (hf z).1) _
  have hs : Uses (internal r.teamᶜ)ᶜ W := by
    intro x y hxy
    dsimp only [W,mild,Channel.L,Channel.R]
    rw [hi.private.1 _ _ hxy,hi.private.2 _ _ hxy,lo.private.1 _ _ hxy,lo.private.2 _ _ hxy]
  have hu := TwoHigh.push (r:=r) (thin p hf hv) hp hs t (!b)
  rw [rest_flip _ _ _ r.team_card,hm] at hu
  refine ⟨_,_,hl,hK,?_,?_⟩
  · linarith only [left_pay r ht p b (show (7/50:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num) hq hr,
      mul_le_mul_of_nonneg_right (level_width r ht p b b) (sq_nonneg (rest t p b r.team))]
  have H : 5*Soft.pay t p (!b) r.teamᶜ W=ratio h k*back t p b r.teamᶜ :=
    mild_pay r t p b he hh
  unfold ratio at H hu ⊢
  linarith only [H,hu,mul_le_mul_of_nonneg_right hg (sq_nonneg (1-rest t p b r.team))]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Combined
