import OddsTilt
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel BandProof
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c : ℝ}

lemma Shape.spread (B : Shape x y z s h k τ) : y-x≤1/100 := by
  linarith only [B.ratio,mul_le_mul_of_nonneg_left B.ho B.hx.1.le,sq_nonneg (2*x-1)]

lemma central_ranges (B : Shape x y z s h k τ) (H : Central z s τ) :
    37/100 ≤ x*y ∧ 196/1000 ≤ x*(1-y) ∧ OneHigh.massD x y s h k ≤ 49/100 ∧
    265/1000 ≤ Harmonic.weight x y τ ∧
    J x y s/Harmonic.weight x y τ ∈ Set.Icc (43/50:ℝ) (13/10) := by
  obtain ⟨hl,hu,_,hd,ht,hs⟩ := H
  have hx : 605/1000 ≤ x := by linarith only [B.spread,hl,B.sum]
  have hy : y≤675/1000 := by linarith only [B.spread,hu,B.sum]
  have hm : 37/100≤x*y := by
    linarith only [B.dist.2,mul_le_mul hl hl (by norm_num) B.mid.1.le]
  have hx' : 196/1000≤x*(1-y) := by
    linarith only [mul_le_mul hx (sub_le_sub_left hy 1) (by norm_num) B.hx.1.le]
  have ho : x*y ≤ 45/100 := by
    linarith only [mul_le_mul hu hu B.mid.1.le (by norm_num),B.dist.1]
  have h1 : 442/1000 ≤ x+y-2*x*y := by
    linarith only [B.sum,B.dist.1,
      mul_nonneg (sub_nonneg.mpr hu) (show 0≤z+670/1000-1 by linarith only [hl])]
  have h2 : x+y-2*x*y ≤ 477/1000 := by
    linarith only [B.sum,B.dist.2,
      mul_nonneg (sub_nonneg.mpr hl) (show 0≤z+610/1000-1 by linarith only [hl])]
  have ha : 265/1000≤Harmonic.weight x y τ := by
    unfold Harmonic.weight
    linarith only [mul_le_mul h1 ht (by norm_num) (by linarith only [h1])]
  have hd' : OneHigh.massD x y s h k ≤49/100 := by
    unfold OneHigh.massD
    linarith only [h2,mul_le_mul ho (sub_le_sub_left hs 1) (sub_nonneg.mpr B.hs.2) (by norm_num),
      mul_le_of_le_one_right (mul_pos B.hx.1 (sub_pos.mpr B.hy.2)).le B.hh,
      mul_le_of_le_one_right (mul_pos B.hy.1 (sub_pos.mpr B.hx.2)).le B.hk]
  have h0 := Harmonic.weight_pos B.hx B.hy B.hu.1
  refine ⟨hm,hx',hd',ha,⟨(le_div_iff₀ h0).mpr ?_,(div_le_iff₀ h0).mpr ?_⟩⟩
  have hg : 2-x-y=gap z := by unfold gap;linarith only [B.sum]
  · have hh : 0≤gap z*s := mul_nonneg (by unfold gap;linarith only [hu])
      (by linarith only [hs])
    have he := mul_le_mul_of_nonneg_right B.dist.2 B.hu.1.le
    unfold lowR at hd
    unfold J dark span off Harmonic.weight
    rw [show 2-x-y=gap z by unfold gap;linarith only [B.sum]]
    linarith only [hd,he,B.dist.1,mul_le_mul_of_nonneg_right B.dist.1 hh,
      congrArg (fun a => a*τ) B.sum]
  have hf : z*z*(3-2*z)≥661/1000 := by
    have hh : 0≤(3-2*z-2*(610/1000))*(z+610/1000)+2*z*(610/1000) :=
      add_nonneg (mul_nonneg (by linarith only [hu]) (by linarith only [hl]))
        (by linarith only [hl])
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hh]
  have hg : 2-x-y=gap z := by unfold gap;linarith only [B.sum]
  have he : gap z≤1 := by unfold gap;linarith only [hl]
  have hw := mul_le_of_le_one_right (sub_nonneg.mpr B.dist.1) he
  have hi := mul_le_mul (mul_le_of_le_one_right B.xy.le he)
    (sub_le_sub_left hs 1) (sub_nonneg.mpr B.hs.2) B.xy.le
  have hj : z*z*(1+gap z)≥661/1000 := by unfold gap;linarith only [hf]
  unfold J dark span off
  rw [hg]
  linarith only [hj,hw,hi,ha,B.dist.2,ho]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
