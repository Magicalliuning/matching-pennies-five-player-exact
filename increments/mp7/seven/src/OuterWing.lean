import OuterPrice
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y s h k τ j : ℝ}

lemma Data.wing (D : Data r t p b x y s h k τ)
    (hd : x*y<τ) (he : jointPay r t p b b=j*back t p b r.teamᶜ) :
    x*y*(τ-1+(2-x-y)*(997/1000)) ≤ τ*(τ-x*y)*j := by
  have H := D.state
  have ht := D.base.interior
  have hx : x*y/τ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨div_nonneg (mul_pos D.hx.open01.1 D.hy.open01.1).le ht.1.le,(div_lt_one ht.1).mpr hd⟩
  have hr := mode r H.adm b b
  have hk (z : Roll) : pair (Channel.L r t b b) (Channel.R r t b b) z∈Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hr.gx.range z).1 (hr.gy.range z).1,
      mul_le_one₀ (hr.gx.range z).2 (hr.gy.range z).1 (hr.gy.range z).2⟩
  have hv : τ^2*(x*y/τ)*a r t p b b=value 7 := by
    rw [show τ^2*(x*y/τ)=x*y*τ by have hh := ht.1; field_simp,D.bright]
  have hu : Pool.shade (back t p b r.teamᶜ) (jointPay r t p b b) τ (x*y/τ) ≤ value 7 :=
    Pool.wing_tight r t b p hk (Combined.weaken hr.private.1 hr.private.2)
      ⟨ht.1.le,ht.2.le⟩ hx hv
  rw [he,H.base.back] at hu
  have hh : ∀ B : ℝ, Pool.shade B (j*B) τ (x*y/τ) =
      (1-x*y*(2-τ))*B-τ*(τ-x*y)*(j*B) := by
    intro B
    have hz := ht.1
    unfold Pool.shade
    field_simp
  rw [hh] at hu
  unfold dark span off at hu
  have hp := mul_pos (mul_pos D.hx.open01.1 D.hy.open01.1) H.base.bpos
  have hh' := off_pos D.hx.open01 D.hy.open01
  unfold off at hh'
  apply le_of_mul_le_mul_right _ H.base.bpos
  linarith only [hu,mul_le_mul_of_nonneg_left D.cost.1 (mul_pos hp hh').le]

theorem Data.far (D : Data r t p b x y s h k τ) (ht : 730/1000<τ) : False := by
  let B := back t p b r.teamᶜ
  let j := jointPay r t p b b/B
  have S := D.state
  have hb : 0<B := S.base.bpos
  have he : jointPay r t p b b=j*B := (div_mul_cancel₀ _ hb.ne').symm
  have hd : x*y<τ := by
    linarith only [ht,mul_le_mul D.hx.2 D.hy.2 D.hy.open01.1.le (by norm_num)]
  have hf := last D.hx D.hy ⟨ht,D.base.interior.2.le⟩ hd (D.wing hd he)
  obtain ⟨hh,hk⟩ := D.bounds (lt_trans (by norm_num) ht)
  have h1 : 101*Outer.major x y τ ≤ 619*(50*(7-4*(h+k)+3*j)) := by
    linarith only [hf,hh,hk]
  have h2 : 0<50*(7-4*(h+k)+3*j) := by linarith only [h1,D.gpos.trans_le D.major]
  apply h1.not_gt
  rw [mul_comm (101:ℝ)]
  apply D.limit h2 (by norm_num)
  have hf' := (PricePair.offers r S.adm p b).2.2
  dsimp only [PricePair.neg,PricePair.due] at hf'
  unfold B at he
  rw [he,S.ha,S.hb] at hf'
  have hl := rest_nn t p (!b) r.team
  rw [rest_flip _ _ _ r.team_card] at hl
  have hr := quarter (show rest t p b r.team∈Set.Icc (0:ℝ) 1 from
    ⟨rest_nn _ _ _ _,sub_nonneg.mp hl⟩)
  linarith only [hf',hr]

theorem Data.near (D : Data r t p b x y s h k τ) :
    19/20≤h ∧ 19/20≤k := by
  have ht : τ ≤ 665/1000 := by
    by_contra! hu
    rcases le_or_gt τ (730/1000) with he|he
    · exact D.middle ⟨hu,he⟩
    exact D.far he
  obtain ⟨_,_,hh,hk⟩ := D.input
  have hp := D.base.interior.1
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [ht,hh,hk]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Outer
