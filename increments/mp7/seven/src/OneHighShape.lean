import OneHighTree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

variable {α β g q d : ℝ}

lemma scalar_gap (hq : 0≤q) (hd : 0<d) (he : (d*(q+1))^2<4*q) :
    d*(1-q)<61/100 := by
  by_contra! hn
  have h0 : 0<1-q :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hn) hd.le
  have h1 := pow_le_pow_left₀ (show (0:ℝ)≤61/100*(q+1) by positivity)
    (mul_le_mul_of_nonneg_right hn (show 0≤q+1 by positivity)) 2
  have h2 := mul_lt_mul_of_pos_right he (pow_pos h0 2)
  linarith only [h1,h2,mul_nonneg h0.le (sq_nonneg (q-1/4)),sq_nonneg (23721*q-5029)]

lemma proportional (H : Direction r t p b x y s g α β) (ho : x≤y)
    (hx : 1≤x+y) : ((1-y*s)*(α/β+1))^2 < 4*(α/β) := by
  obtain ⟨ha,hb,hc⟩ := H.strict
  have hd := H.balance
  unfold theta at hd
  have h1 : 0<1-y*s := sub_pos.mpr
    ((mul_le_of_le_one_right H.base.ypos.1.le H.base.range.2).trans_lt H.base.ypos.2)
  have h2 : (1-y*s)*(α+β) ≤ α+β-1 := by
    have ht : theta x y s ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx) H.base.range.1.le)
    have hv := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr H.sum.le)
    unfold theta at hv
    linarith only [hd,hv,mul_le_mul_of_nonneg_right ho (mul_pos H.base.range.1 ha).le]
  have h3 := pow_le_pow_left₀ (mul_nonneg h1.le (add_pos ha hb).le) h2 2
  apply lt_of_mul_lt_mul_right _ (pow_pos hb 2).le
  have he : ((1-y*s)*(α/β+1))^2*β^2=((1-y*s)*(α+β))^2 := by
    rw [←mul_pow,mul_assoc,add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
  rw [he,show 4*(α/β)*β^2=4*α*β by field_simp]
  exact h3.trans_lt hc

lemma separated (H : Direction r t p b x y s g α β) (ho : x≤y) (hx : 1≤x+y)
    (ha : h=y*s*(1+α*g)) (hb : 1=x*s*(1+β*g)) :
    39/100<h := by
  obtain ⟨hp,hq,_⟩ := H.strict
  have hd : 0<1-y*s := sub_pos.mpr
    ((mul_le_of_le_one_right H.base.ypos.1.le H.base.range.2).trans_lt H.base.ypos.2)
  have hh := scalar_gap (div_pos hp hq).le hd (proportional H ho hx)
  have h1 : (1-y*s)*(α/β) ≤ h-y*s := by
    apply le_of_mul_le_mul_right _ hq
    rw [mul_assoc,div_mul_cancel₀ _ hq.ne']
    have h2 := mul_le_mul_of_nonneg_right ho (mul_pos H.base.range.1
      (mul_pos hp (add_pos zero_lt_one (mul_pos hq H.up)))).le
    linarith only [h2,congrArg (fun a => a*α) hb,congrArg (fun a => a*β) ha]
  linarith only [hh,h1]

structure Range (x y s h : ℝ) : Prop where
  old : TwoHigh.Range x y s
  large : 31/100<s
  low : y*s<h
  upper : h≤1
  strict : 1≤x+y → 39/100<h

lemma range_of (H : Direction r t p b x y s g α β) (e : Entries r t p b x y w)
    (ho : x≤y) (hu : u r t p b b=h*back t p b r.teamᶜ)
    (hv : v r t p b b=back t p b r.teamᶜ) :
    Range x y s h := by
  have ha : h=y*s*(1+α*g) := by
    apply mul_right_cancel₀ H.base.bpos.ne'
    rw [←hu,H.lift]
    ring
  have hb : 1=x*s*(1+β*g) := by
    apply mul_right_cancel₀ H.base.bpos.ne'
    rw [one_mul]
    linarith only [H.more,hv]
  refine ⟨⟨H.base.xpos,H.base.ypos,H.base.range,ho⟩,H.base.large e ho,?_,?_,
    fun hx => separated H ho hx ha hb⟩
  · rw [ha]
    exact lt_mul_of_one_lt_right (mul_pos H.base.ypos.1 H.base.range.1)
      (lt_add_of_pos_right _ (mul_pos H.strict.1 H.up))
  apply le_of_mul_le_mul_right _ H.base.bpos
  rw [←hu,one_mul]
  exact (TwoHigh.u_less r e.adm p b b).1

lemma Range.hpos (h0 : Range x y s h) : 0<h :=
  (mul_pos h0.old.hy.1 h0.old.hs.1).trans h0.low


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
