import OuterCert
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {x y t s h k j n K Y : ℝ}
def scale (t : ℝ) := 400*t-1
def major (x y t : ℝ) := 8*x*y*t*(1000*(1-x*y)-997*x*y*(2-x-y))
def upper (x t : ℝ) := 399*x / scale t

lemma first (hx : Band x) (hy : Band y) (ht : t∈Set.Ioc (665/1000:ℝ) (730/1000)) :
    major x y t*(1+(1-upper x t)^2) ≤ 619*Harmonic.charge (upper y t) (upper x t) := by
  have hP : Cubes.Law.on (window 665 730) ⟨x,y,t⟩ := by
    norm_num [Cubes.Law.on,window,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2,ht.1,ht.2]
  have hh := Cubes.Law.nonneg hP inside
  simp only [tilt,fee,Cubes.Law.minus,Cubes.Law.power,Cubes.Law.eval,
    Nat.cast_one,Nat.cast_ofNat] at hh
  have hd : 0<scale t := by unfold scale;linarith only [ht.1]
  apply le_of_mul_le_mul_left _ (show 0<5*scale t^2 by positivity)
  have hu : scale t*upper x t=399*x := mul_div_cancel₀ _ hd.ne'
  have hv : scale t*upper y t=399*y := mul_div_cancel₀ _ hd.ne'
  have hp : 5*scale t^2*(major x y t*(1+(1-upper x t)^2)) =
      5*major x y t*(scale t^2+(scale t-399*x)^2) := by rw [←hu];ring
  rw [hp]
  have h1 := congrArg (fun a => a*scale t) hu
  have h2 := congrArg (fun a => a*scale t) hv
  unfold Harmonic.charge major scale at *
  linarith only [hh,h1,h2]

lemma last (hx : Band x) (hy : Band y) (ht : t∈Set.Ioc (730/1000:ℝ) 1)
    (hd : x*y<t)
    (hj : x*y*(t-1+(2-x-y)*(997/1000)) ≤ t*(t-x*y)*j) :
    101*major x y t ≤ 619*50*(7-4*(upper x t+upper y t)+3*j) := by
  have hP : Cubes.Law.on (window 730 1000) ⟨x,y,t⟩ := by
    norm_num [Cubes.Law.on,window,Petal.Segment.inside]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2,ht.1,ht.2]
  have hh := Cubes.Law.nonneg hP outside
  simp only [outer,fee,Cubes.Law.minus,Cubes.Law.eval,
    Nat.cast_one,Nat.cast_ofNat] at hh
  have ha : 0<scale t := by unfold scale;linarith only [ht.1]
  have hb : 0<t := lt_trans (by norm_num) ht.1
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (mul_pos
    (show (0:ℝ)<1000 by norm_num) ha) hb) (sub_pos.mpr hd))
  have hu : scale t*upper x t=399*x := mul_div_cancel₀ _ ha.ne'
  have hv : scale t*upper y t=399*y := mul_div_cancel₀ _ ha.ne'
  have h1 := congrArg (fun a => a*t*(t-x*y)) hu
  have h2 := congrArg (fun a => a*t*(t-x*y)) hv
  have h3 := mul_le_mul_of_nonneg_left hj ha.le
  unfold major scale at *
  linarith only [hh,h1,h2,h3]

lemma wage_bound (hK : K∈Set.Icc (87/100:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) (hkn : k≤n) (hk : k≤K) :
    2*Porch.wage (1/2) n ≤ 1+(1-K)^2+2/5*(K-k) := by
  rcases le_total k (4/5) with hl|hl
  · linarith only [(Porch.wage_half hn).1,hK.1,hl,sq_nonneg (1-K)]
  have he := Porch.wage_Q hn hkn
  unfold Porch.Q at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr hk)
    (show 0≤k+K-8/5 by linarith only [hl,hK.1])]

lemma priced {G : ℝ} (hK : K∈Set.Icc (87/100:ℝ) 1)
    (hn : n ∈ Set.Icc (0:ℝ) 1) (hkn : k≤n) (hk : k≤K) (hh : h≤Y)
    (hy : 0≤Y) (hg : 0≤G)
    (hc : G*(1+(1-K)^2) ≤ 619*Harmonic.charge Y K) :
    G*(2*Porch.wage (1/2) n) ≤ 619*Harmonic.charge h k := by
  unfold Harmonic.charge at hc ⊢
  have h1 : G*2/5≤619 := by linarith only [hc,mul_nonneg hg (sq_nonneg (1-K)),hK.1,hy]
  linarith only [mul_le_mul_of_nonneg_left (wage_bound hK hn hkn hk) hg,hc,
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hk),hh]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
