import OddsReduce
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Harmonic BandProof
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c T C : ℝ}

structure Info (r : Triangle) (t : Tab) (p : Bias) (b : Bool)
    (x y z s h k τ q : ℝ) : Prop where
  state : OneHigh.State r t p b x y s h k
  shape : Shape x y z s h k τ
  rate : τ*a r t p b b=averageT r t p b
  base : Rebalance.Restrictions x y s h k τ
  frac : a r t p b (!b)=q^2*a r t p b b
  hq : q∈Set.Ioc (0:ℝ) (1/20)

lemma Info.bright (D : Info r t p b x y z s h k τ q) :
    value 7=x*y*τ*a r t p b b := by rw [mul_assoc,D.rate,D.state.base.front]

lemma Info.gpos (D : Info r t p b x y z s h k τ q) :
    0<20000*(8*x*y*τ*J x y s) := by
  have hj : 0<J x y s :=
    pos_of_mul_pos_left ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq D.state.base.back)
      D.state.base.bpos.le
  have hx := D.shape.hx.1
  have hy := D.shape.hy.1
  have ht := D.base.interior.1
  positivity

lemma Info.major (D : Info r t p b x y z s h k τ q) :
    20000*(8*x*y*τ*J x y s)≤gain z s τ :=
  D.shape.gain_le (pos_of_mul_pos_left
    ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq D.state.base.back) D.state.base.bpos.le)

lemma Info.limit (D : Info r t p b x y z s h k τ q)
    (hT : 0<T) (hc : 0≤C)
    (hh : 16*T*(a r t p b b*back t p b r.teamᶜ) ≤ C) :
    12380*T<gain z s τ*C := by
  have he : 128*value 7^2=
      8*x*y*τ*J x y s*(16*(a r t p b b*back t p b r.teamᶜ)) := by
    rw [sq]
    conv_lhs => arg 2;arg 1;rw [D.bright]
    conv_lhs => arg 2;arg 2;rw [D.state.base.back]
    unfold J;ring
  have hp := lt_trans (by norm_num : (619/1000:ℝ)<6191442904430897288/(10:ℝ)^19)
    necessary_product
  rw [he] at hp
  linarith only [mul_lt_mul_of_pos_right hp hT,mul_le_mul_of_nonneg_left hh D.gpos.le,
    mul_le_mul_of_nonneg_right D.major hc]

lemma Info.tilted_price (D : Info r t p b x y z s h k τ q) :
    ∃ n∈Set.Icc (0:ℝ) 1, k≤n ∧
      12380*charge h k < gain z s τ*(2*Porch.wage (1/2) n) := by
  have S := D.state
  let F := Channel.L r t b b
  let G := Channel.R r t b b
  let m := avg p F
  let n := avg p G
  have H := mode r S.adm b b
  have hm : m ∈ Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit H.gx.1)
  have hn : n ∈ Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit H.gy.1)
  have hn' : k≤n := by
    apply le_of_mul_le_mul_right _ S.base.bpos
    rw [←S.hb]
    exact negative H.gy (raw_falls S.adm _ _) _
  have hc : (1/2:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  let P := Petal.shift p b (1/2) hc
  have hf := Porch.sparse_of (X:=F) (by simp [Triangle.team]) (by simp [Triangle.team]) r.ij H.left
  have hg : Uses (star r.j) G := H.right.weaken (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2.1⟩)
  have hout : r.j∉r.teamᶜ := by simp [Triangle.team]
  have hfour : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  have hp : Porch.Prices p r.j r.teamᶜ b G hc (Porch.rate (1/2) n) :=
    fun _ h => Porch.primary hc (binary_unit H.gy.1) (h.trans (Petal.neighbors hout)) _ _
  have hu := Porch.tilted_bound S.adm hout hfour hf.1 hf.2 hg (Porch.rate_nn _ _) hp
  rw [Porch.ms_binary (F:=F) p H.gx.1] at hu
  have hu' : Uses (star r.j) (Soft.rebate 1 (1/2) G) := by
    intro z v he
    rw [Soft.rebate,Soft.rebate,hg _ _ he]
  have hv : ∀ U⊆r.teamᶜ, Petal.bill p r.j (!b) U (Soft.rebate 1 (1/2) G)^2 ≤
      comparison P r.j (!b) U * (1-1/2*n)^2 :=
    fun _ ht => Petal.dim_fee hc (binary_unit H.gy.1) p b (ht.trans (Petal.neighbors hout))
  have hv' := Porch.tilted_bound S.adm hout hfour (Porch.outside_uses hf.1 (2/5))
    (Porch.outside_uses hf.2 (2/5)) hu' (Petal.cp hc hn.2).le hv
  have hs := Soft.level_both t p P b hout hfour
  rw [hs,Porch.ms_out (F:=F) p H.gx.1] at hv'
  let l := Soft.level t p P b r.teamᶜ r.j
  have hl : l∈Set.Icc (0:ℝ) 1 :=
    ⟨Soft.level_nn _ _ _ _ _ _,sub_nonneg.mp (hs ▸ Soft.level_nn _ _ _ _ _ _)⟩
  have hC : 0<charge h k := by
    unfold charge;linarith only [S.extreme.2.2.1,S.extreme.2.2.2]
  have hn0 := Porch.wage_nn hc hn
  refine ⟨n,hn,hn',D.limit (C:=2*Porch.wage (1/2) n) hC (mul_nonneg (by norm_num) hn0) ?_⟩
  have h1 : a r t p b b≤Real.sqrt m*Porch.rate (1/2) n*l^2 := hu
  have h2 : charge h k*back t p b r.teamᶜ≤2*(Porch.load (2/5) m*(1-1/2*n)*(1-l)^2) :=
    (bill S).trans (mul_le_mul_of_nonneg_left hv' (by norm_num))
  have h3 := mul_le_mul h1 h2 (mul_pos hC S.base.bpos).le
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Porch.rate_nn _ _)) (sq_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left (Outer.quarter hl)
    (mul_nonneg (Porch.spent_nn (2/5) m) hn0)
  have h5 := mul_le_mul_of_nonneg_right (Porch.spent_low hm) hn0
  unfold Porch.spent Porch.wage at h4 h5
  unfold Porch.wage
  linarith only [h3,h4,h5]

lemma Info.input {z₀ : ℝ} (D : Info r t p b x y z₀ s h k τ q) :
    let z := prob (p r.e) b
    Outer.scale τ≤399*z ∧ z≤τ := by
  let z := prob (p r.e) b
  have hz : z∈Set.Icc (0:ℝ) 1 := prob_range _ _
  have hp := D.state.base.apos.trans D.state.above
  have he := D.rate
  unfold averageT Channel.gauge linear at he
  change τ*a r t p b b=z*a r t p b b+(1-z)*a r t p b (!b) at he
  have hz' : z≤τ := by
    have hlow : 0≤a r t p b (!b) := by
      have g := mode r D.state.adm b (!b)
      exact avg_nonneg (fun x => mul_nonneg
        (mul_nonneg (g.gx.range x).1 (g.gy.range x).1) (raw_nn _ _ _ x)) _
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,mul_nonneg (sub_nonneg.mpr hz.2) hlow]
  have hq := pow_le_pow_left₀ D.hq.1.le D.hq.2 2
  have hlow : 400*a r t p b (!b)≤a r t p b b := by
    linarith only [D.frac,mul_le_mul_of_nonneg_right hq hp.le]
  refine ⟨?_,hz'⟩
  · apply le_of_mul_le_mul_right _ hp
    change Outer.scale τ*a r t p b b ≤ 399*z*a r t p b b
    unfold Outer.scale
    linarith only [he,mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hz.2)]

theorem Info.unpriced (D : Info r t p b x y z s h k τ q) (hP : Price z s τ) : False := by
  obtain ⟨hl,hK,hc⟩ := hP
  let K := Outer.upper z τ
  have h0 := D.input.1
  obtain ⟨h1,h2,_⟩ := D.state.extreme
  have hs := D.state.base.range
  obtain ⟨h3,h4⟩ := D.state.bands
  have hu : h*Outer.scale τ≤399*y := by
    linarith only [mul_le_mul_of_nonneg_right h0 ((mul_pos D.shape.hy.1 hs.1).trans h1).le,
      h4,mul_le_of_le_one_right D.shape.hy.1.le hs.2]
  have hv : k*Outer.scale τ≤399*x := by
    linarith only [mul_le_mul_of_nonneg_right h0 ((mul_pos D.shape.hx.1 hs.1).trans h2).le,
      h3,mul_le_of_le_one_right D.shape.hx.1.le hs.2]
  have hk : k≤K := (le_div_iff₀ hl).mpr (by linarith only [hv,D.shape.ho,D.shape.sum])
  have hh : h+k≤2*K := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc,show K*Outer.scale τ=399*z from div_mul_cancel₀ _ hl.ne']
    linarith only [hu,hv,D.shape.sum]
  obtain ⟨n,hn,hkn,hp⟩ := D.tilted_price
  have hg := D.gpos.trans_le D.major
  have hw := Outer.wage_bound hK hn hkn hk
  change gain z s τ*(1+(1-K)^2)≤12380*charge K K at hc
  have he : (87/100:ℝ)≤K := hK.1
  unfold charge at hp hc
  have hg' : gain z s τ*2/5≤12380*(3/5) := by
    linarith only [hc,mul_nonneg hg.le (sq_nonneg (1-K)),he]
  linarith only [hp,hc,mul_le_mul_of_nonneg_left hw hg.le,hh,
    mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hk)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
