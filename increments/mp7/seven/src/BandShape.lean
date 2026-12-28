import BandBudget
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {x y t s h k u q A : ℝ}

structure Shape (x y t s h k u : ℝ) : Prop where
  hx : Band x
  hy : Band y
  ho : x≤y
  sum : x+y=2*t
  hs : s∈Set.Ioc (31/100:ℝ) 1
  hh : h≤1
  hk : k≤1
  hu : u∈Set.Ioo (0:ℝ) 1
  link : OneHigh.massD x y s h k*u=TwoHigh.meanNum x y s

lemma Shape.mid (B : Shape x y t s h k u) : Band t :=
  ⟨by linarith only [B.sum,B.hx.1,B.hy.1],by linarith only [B.sum,B.hx.2,B.hy.2]⟩

lemma Shape.dist (B : Shape x y t s h k u) :
    x*y ≤ t*t ∧ t*t-x*y ≤ 1/40000 := by
  have he := congrArg (fun a => a^2) B.sum
  have hd : y-x≤1/100 := by linarith only [B.hx.1,B.hy.2]
  constructor
  · linarith only [he,sq_nonneg (y-x)]
  linarith only [he,pow_le_pow_left₀ (sub_nonneg.mpr B.ho) hd 2]

lemma Shape.xy (B : Shape x y t s h k u) : 0<x*y := mul_pos B.hx.open01.1 B.hy.open01.1

lemma Shape.axis (B : Shape x y t s h k u) :
    x*y*(w t s-u*(1-s))=u*(x*(1-y)*h+y*(1-x)*k) := by
  have hl := B.link
  unfold OneHigh.massD TwoHigh.meanNum theta at hl
  unfold w
  rw [←B.sum]
  linarith only [hl]

lemma Shape.high (B : Shape x y t s h k u) :
    norm t u*((h+k)/2) ≤ hiPay t s u := by
  have h1 : 0≤22*gap t*(x*y)-43*t*y*(1-x) := by
    have hd : t-x ≤ 1/200 := by linarith only [B.sum,B.hx.1,B.hy.2]
    have hm : 0≤x*(1-t)-43*(t-x) := by
      linarith only [hd,mul_le_mul B.hx.1 (sub_le_sub_left B.mid.2 1)
        (by norm_num) B.hx.open01.1.le]
    unfold gap
    linarith only [mul_nonneg B.hy.open01.1.le hm]
  have h2 : 0≤22*gap t*(x*y)-43*t*x*(1-y) := by
    linarith only [h1,mul_le_mul_of_nonneg_left B.ho B.mid.open01.1.le]
  have h3 : 44*gap t*(x*y)*((h+k)/2) ≤
      43*t*(x*(1-y)*h+y*(1-x)*k)+gap t*(x*y) := by
    have ha := mul_le_of_le_one_right h1 B.hk
    have hb := mul_le_of_le_one_right h2 B.hh
    unfold gap at *
    linarith only [ha,hb,B.dist.1,congrArg (fun a => t*a) B.sum]
  apply le_of_mul_le_mul_left _ B.xy
  unfold norm hiPay
  linarith only [mul_le_mul_of_nonneg_left h3 B.hu.1.le,
    congrArg (fun a => 43*t*a) B.axis]

lemma Shape.low (B : Shape x y t s h k u)
    (hc : 0≤A) (hl : x*y*(1-s)+2*x*(1-y)*A ≤ OneHigh.massD x y s h k*q^2) :
    norm t u*A ≤ loPay t s u q := by
  have h1 : 0≤45*t*2*x*(1-y)-44*gap t*(x*y) := by
    have hd : y-t ≤ 1/200 := by linarith only [B.sum,B.hx.1,B.hy.2]
    have hm : 0≤t*(1-y)-44*(y-t) := by
      linarith only [hd,mul_le_mul B.mid.1 (sub_le_sub_left B.hy.2 1)
        (by norm_num) B.mid.open01.1.le]
    unfold gap
    linarith only [mul_nonneg B.hx.open01.1.le hm]
  have he : OneHigh.massD x y s h k*u=x*y*w t s := by
    rw [B.link,w,←B.sum];rfl
  apply le_of_mul_le_mul_left _ B.xy
  unfold norm loPay
  linarith only [mul_nonneg h1 (mul_nonneg B.hu.1.le hc),
    mul_le_mul_of_nonneg_left hl (mul_pos (mul_pos (by norm_num : (0:ℝ)<45)
      B.mid.open01.1) B.hu.1).le,congrArg (fun z => 45*t*z*q^2) he]

lemma Shape.height (B : Shape x y t s h k u) : limit t s u<0 := by
  have hw : 0<w t s := by
    unfold w
    linarith only [mul_le_of_le_one_right
      (show 0≤2*t-1 by linarith only [B.mid.1]) B.hs.2,B.mid.2]
  have ht : lowR t≤40000*x*y := by unfold lowR;linarith only [B.dist.2]
  have hd : 40000*OneHigh.massD x y s h k < 40000*(2*t-t*t*(1+s))+3 := by
    have hl := mul_le_of_le_one_right
      (mul_pos B.hx.open01.1 (sub_pos.mpr B.hy.open01.2)).le B.hh
    have hr := mul_le_of_le_one_right
      (mul_pos B.hy.open01.1 (sub_pos.mpr B.hx.open01.2)).le B.hk
    unfold OneHigh.massD
    linarith only [hl,hr,B.sum,B.dist.2,mul_le_of_le_one_right (sub_nonneg.mpr B.dist.1) B.hs.2]
  have he : OneHigh.massD x y s h k*u=x*y*w t s := by
    rw [B.link,w,←B.sum];rfl
  unfold limit
  linarith only [mul_lt_mul_of_pos_right hd B.hu.1,he,mul_le_mul_of_nonneg_right ht hw.le]

lemma Shape.gain_le (B : Shape x y t s h k u) (hj : 0<J x y s) :
    20000*(8*x*y*u*J x y s)≤gain t s u := by
  have hd : 20000*J x y s ≤ 20000*(1-t*t-t*t*gap t*s)+1 := by
    have he : gap t*s≤1 := mul_le_of_le_one_right
      (show 0≤gap t by unfold gap;linarith only [B.mid.2]) B.hs.2 |>.trans
        (by unfold gap;linarith only [B.mid.1])
    have hv := mul_le_of_le_one_right (sub_nonneg.mpr B.dist.1) he
    have hf : 2-x-y=gap t := by unfold gap; linarith only [B.sum]
    unfold J dark span off
    rw [hf];linarith only [hv,B.dist.2]
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left hd
    (mul_nonneg (mul_self_nonneg t) B.hu.1.le),mul_le_mul_of_nonneg_right B.dist.1
    (mul_pos B.hu.1 hj).le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.BandProof
