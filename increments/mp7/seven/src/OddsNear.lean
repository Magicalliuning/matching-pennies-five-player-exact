import OddsCentral
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel BandProof
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool}
  {x y z s h k τ q j l m n c : ℝ}

lemma Info.zone (D : Info r t p b x y z s h k τ q) (C : Central z s τ) :
    Harmonic.Zone x y s h k τ q := by
  obtain ⟨hm,hx,hd,ha,hc⟩ := central_ranges D.shape C
  obtain ⟨hl,hu,ht,_,ht',_⟩ := C
  have B := D.shape
  have S := D.state
  have hb := S.base.bpos
  let K := back t p b r.teamᶜ
  let A := (u r t p b (!b)+v r t p b (!b))/(2*K)
  have hK : 0<K := S.base.bpos
  have he : u r t p b (!b)+v r t p b (!b)=2*A*K := by unfold A;field_simp
  obtain ⟨h0,h1⟩ := Harmonic.low_cost S D.frac he
  have h2 := mul_le_mul hd (pow_le_pow_left₀ D.hq.1.le D.hq.2 2)
    (sq_nonneg _) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right hx h0
  have hs0 := sub_nonneg.mpr B.hs.2
  have hs : 996/1000 ≤ s := by
    linarith only [h1,h2,h3,h0,mul_le_mul_of_nonneg_right hm hs0]
  have hc' : 2*A≤63/10000 := by
    linarith only [h1,h2,h3,mul_nonneg B.xy.le hs0]
  have h4 : τ*h+63/10000≥y*s ∧ τ*k+63/10000≥x*s := by
    have au := S.base.bright
    have av := S.base.dull
    rw [Channel.gauge,linear,S.ha] at au
    rw [Channel.gauge,linear,S.hb] at av
    have hp := (prob_range (p r.e) b).1
    have hU : 0≤u r t p b (!b) := avg_nonneg (fun w =>
      mul_nonneg ((mode r S.adm b (!b)).gx.range w).1 (raw_nn _ _ _ w)) _
    have hV : 0≤v r t p b (!b) := avg_nonneg (fun w =>
      mul_nonneg ((mode r S.adm b (!b)).gy.range w).1 (raw_nn _ _ _ w)) _
    have hh := (mul_pos B.hy.1 S.base.range.1).trans S.extreme.1
    have hk := (mul_pos B.hx.1 S.base.range.1).trans S.extreme.2.1
    unfold K at he
    constructor <;> apply le_of_mul_le_mul_right _ hb
    · linarith only [au,he,hV,mul_nonneg hp hU,mul_le_mul_of_nonneg_right hc' hb.le,
        mul_le_mul_of_nonneg_right D.input.2 (mul_pos hh hb).le]
    linarith only [av,he,hU,mul_nonneg hp hV,mul_le_mul_of_nonneg_right hc' hb.le,
      mul_le_mul_of_nonneg_right D.input.2 (mul_pos hk hb).le]
  have hy : z-5/1000≤x := by linarith only [B.sum,B.spread]
  have h5 := mul_le_mul hy hs (by norm_num) B.hx.1.le
  have h6 := mul_le_mul_of_nonneg_right B.ho S.base.range.1.le
  refine ⟨?_,?_,D.hq.2,hc,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ B.hu.1
    linarith only [hl,ht,h4.1,h5,h6]
  · apply le_of_mul_le_mul_left _ B.hu.1
    linarith only [hl,ht,h4.2,h5]
  · linarith only [hd,hx]
  · linarith only [ha,mul_le_mul hd (sub_le_sub_left ht' 1)
      (sub_nonneg.mpr B.hu.2.le) (by norm_num)]
  linarith only [ha,B.spread,mul_le_of_le_one_right (sub_nonneg.mpr B.ho) B.hu.2.le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Odds
