import ExtremeDrop
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {i : Player}
  {s w x y a l : ℝ} {g : Kernel} {S U : Team}

lemma Gpos (hx : x∈Set.Ioo (0:ℝ) 1) : 0<G x := by
  unfold G
  have h1 := sub_pos.mpr hx.2
  have h2 : 0<10000-9700*x := by linarith only [hx.2]
  have h0 := hx.1
  positivity

lemma price (hx : x∈Set.Ioo (0:ℝ) 1) (ha : a≤x)
    (H : Petal.Restricted p t i S b g a (delta x)) (hu : U⊆S) :
    Petal.bill p i b U g^2 ≤ comparison
      (Petal.shift p b 0 (by norm_num)) i b U*(6190/G x)^2 := by
  obtain ⟨hb,_⟩ := Petal.bill_ok p b (hu.trans (Petal.neighbors H.out)) H.unit
  have hp := Soft.cmp_in p b i U
  rcases hp.1.eq_or_lt with e|e
  · rw [le_antisymm (hb.2.trans e.ge) hb.1,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (Soft.cmp_in _ _ _ _).1 (sq_nonneg _)
  obtain ⟨z,hz,he⟩ := Petal.gap_root e hb
  have hs := (H.bill_fee hu hz he).trans (add_le_add ha le_rfl)
  rw [he] at hs ⊢
  have hh := scalar hx hz hp hs
  have hc : (0:ℝ)∈Set.Icc (0:ℝ) (1/2) := by norm_num
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos (Gpos hx) _),mul_comm _ (G x^2)]
  exact hh.trans (mul_le_mul_of_nonneg_right (Petal.raise _ _ _ _ hc) (sq_nonneg _))

lemma compare (hx : x∈Set.Ioo (0:ℝ) 1) (ha : a≤x)
    (H : Petal.Restricted p t i S b g a (delta x)) :
    16*G x*Soft.pay t p b S g*back t p b S ≤ 6190 := by
  have hc : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by norm_num
  let q := Petal.shift p b 0 hc
  let l := Soft.level t p q b S i
  have h0 := Gpos hx
  have h1 : Soft.pay t p b S g ≤ 6190/G x*l^2 :=
    Soft.bound H.adm H.out H.four H.uses (div_nonneg (by norm_num) h0.le)
      (fun _ h => price hx ha H h)
  have hu : Uses (star i) (Soft.rebate 1 0 g) := by
    intro z w hw; simp [Soft.rebate]
  have h2 := Soft.bound H.adm H.out H.four hu (by norm_num : 0≤1-0*avg p g)
    (b:= !b) (p:=p) (q:=q)
    (fun _ h => Petal.dim_fee hc H.unit _ _ (h.trans (Petal.neighbors H.out)))
  have h3 := Soft.level_both t p q b H.out H.four
  rw [h3] at h2
  simp only [Soft.pay,Soft.rebate,zero_mul,sub_zero,one_mul] at h2
  have h4 : back t p b S≤(1-l)^2 := h2
  rw [div_mul_eq_mul_div,le_div_iff₀ h0] at h1
  have hl : l∈Set.Icc (0:ℝ) 1 :=
    ⟨Soft.level_nn _ _ _ _ _ _,sub_nonneg.mp (h3 ▸ Soft.level_nn _ _ _ _ _ _)⟩
  have h5 := mul_le_mul h1 h4 H.pos.le (mul_nonneg (by norm_num) (sq_nonneg _))
  linarith only [h5,Outer.quarter hl]

lemma gain_bound (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hs : s∈Set.Ioc (0:ℝ) 1) (hh : 97/100≤y*s) (hj : 0<J x y s) :
    10000*(8*x*y*J x y s)≤G x := by
  have h0 : 97/100 ≤ y := hh.trans (mul_le_of_le_one_right hy.1.le hs.2)
  have h1 : (1-y)*(1-y*s) ≤ (3/100:ℝ)*(3/100) :=
    mul_le_mul (by linarith only [h0]) (by linarith only [hh])
      (sub_nonneg.mpr ((mul_le_of_le_one_right hy.1.le hs.2).trans hy.2.le)) (by norm_num)
  have h2 : 10000*J x y s ≤ (1-x)*(10000-9700*x)+9*x := by
    unfold J dark span off
    linarith only [mul_le_mul_of_nonneg_left h1 hx.1.le,
      mul_le_mul_of_nonneg_left hh (mul_pos hx.1 (sub_pos.mpr hx.2)).le]
  have h3 := mul_le_of_le_one_right (mul_pos hx.1 hj).le hy.2.le
  unfold G
  linarith only [mul_le_mul_of_nonneg_left h2 hx.1.le,h3]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
