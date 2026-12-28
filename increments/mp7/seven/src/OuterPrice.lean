import OuterData
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Harmonic
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ q j l m n c T C : ℝ}

lemma Data.bright (D : Data r t p b x y s h k τ) :
    value 7=x*y*τ*a r t p b b := by rw [mul_assoc,D.rate,D.state.base.front]

lemma Data.gpos (D : Data r t p b x y s h k τ) :
    0<1000*(8*x*y*τ*J x y s) := by
  have hj : 0<J x y s :=
    pos_of_mul_pos_left ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq D.state.base.back)
      D.state.base.bpos.le
  have hx := D.hx.open01.1
  have hy := D.hy.open01.1
  have ht := D.base.interior.1
  positivity

lemma Data.limit (D : Data r t p b x y s h k τ)
    (hT : 0<T) (hc : 0≤C)
    (hh : 16*T*(a r t p b b*back t p b r.teamᶜ) ≤ C) :
    619*T<Outer.major x y τ*C := by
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

lemma quarter (hl : l∈Set.Icc (0:ℝ) 1) : 16*l^2*(1-l)^2 ≤ 1 := by
  linarith only [pow_le_pow_left₀ (mul_nonneg hl.1 (sub_nonneg.mpr hl.2))
    (show l*(1-l)≤1/4 by linarith only [sq_nonneg (2*l-1)]) 2]

lemma Data.tilted_price (D : Data r t p b x y s h k τ) :
    ∃ n∈Set.Icc (0:ℝ) 1, k≤n ∧
      619*charge h k < Outer.major x y τ*(2*Porch.wage (1/2) n) := by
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
  have h4 := mul_le_mul_of_nonneg_left (quarter hl)
    (mul_nonneg (Porch.spent_nn (2/5) m) hn0)
  have h5 := mul_le_mul_of_nonneg_right (Porch.spent_low hm) hn0
  unfold Porch.spent Porch.wage at h4 h5
  unfold Porch.wage
  linarith only [h3,h4,h5]

theorem Data.middle (D : Data r t p b x y s h k τ)
    (ht : τ∈Set.Ioc (665/1000:ℝ) (730/1000)) : False := by
  obtain ⟨n,hn,hkn,hp⟩ := D.tilted_price
  obtain ⟨hh,hk⟩ := D.bounds ht.1
  have hs : 0<scale τ := by unfold scale;linarith only [ht.1]
  have hK : upper x τ ∈ Set.Icc (87/100:ℝ) 1 := by
    rw [upper,Set.mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs]
    unfold scale
    constructor <;> linarith only [D.hx.1,D.hx.2,ht.1,ht.2]
  have hy : 0≤upper y τ := div_nonneg (mul_nonneg (by norm_num) D.hy.open01.1.le) hs.le
  exact hp.not_ge (priced hK hn hkn hk hh hy (D.gpos.le.trans D.major) (first D.hx D.hy ht))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
