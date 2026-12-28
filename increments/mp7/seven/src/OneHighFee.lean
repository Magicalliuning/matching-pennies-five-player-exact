import OneHighShape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

lemma half_legal (hm : m∈Set.Icc (0:ℝ) 1) (hn : n∈Set.Icc (0:ℝ) 1) :
    Legal (1/2) 0 (1-m) (1-n) := by
  refine ⟨by norm_num,le_rfl,by norm_num,by linarith only [hm.1],by norm_num,?_⟩
  unfold Solo.budget
  linarith only [hm.2,mul_nonneg hm.1 (sub_nonneg.mpr hm.2),
    mul_nonneg hm.1 (sub_nonneg.mpr hn.2)]

lemma half_square (hm : m∈Set.Icc (0:ℝ) 1) (n : ℝ) :
    m*budget (1/2) 0 (1-m) (1-n)^2≤1 := by
  unfold Solo.budget
  linarith only [mul_nonneg (sq_nonneg (1-m)) (show 0≤4-m by linarith only [hm.2])]

theorem half (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool)
    (hu : u r t p b c = h*back t p b r.teamᶜ) :
    (3-h)*(a r t p b c*back t p b r.teamᶜ)≤
      2*(rest t p b r.team^2*(1-rest t p b r.team)^2) := by
  let F := Channel.L r t b c
  let G := Channel.R r t b c
  let L := rest t p b r.team
  let D := budget (1/2) 0 (1-avg p F) (1-avg p G)
  have hc := mode r ht b c
  have hf : avg p F∈Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit hc.gx.1)
  have hg : avg p G∈Set.Icc (0:ℝ) 1 := Soft.avg_unit p (binary_unit hc.gy.1)
  have hp : 0≤D := by
    unfold D Solo.budget
    linarith only [hf.2]
  have hi : Uses (internal r.teamᶜ)ᶜ (mix (1/2) 0 F G) := by
    intro z y he
    unfold Solo.mix F G Channel.L Channel.R
    rw [hc.private.1 z y he,hc.private.2 z y he]
  have he := TwoHigh.push (r:=r) (mixed_envelope p hc.gx.1 hc.gy.1
    (hc.independent p) (half_legal hf hg)) hp hi t (!b)
  rw [pay_mix,rest_flip _ _ _ r.team_card] at he
  have h1 : (3-h)*back t p b r.teamᶜ≤2*D*(1-L)^2 := by
    change crossPay t p b r.teamᶜ (leaf r t b c r.i)=_ at hu
    rw [hu] at he
    unfold L D F G Channel.L Channel.R
    linarith only [he]
  have h2 : a r t p b c ≤ Real.sqrt (avg p F)*L^2 := by
    have hu : Envelope p F ((Real.sqrt (avg p F))^2) := by
      rw [Real.sq_sqrt hf.1]
      exact simple_envelope p (binary_unit hc.gx.1)
    apply le_trans _ (TwoHigh.push (r:=r) hu (Real.sqrt_nonneg _)
      hc.private.1 t b)
    unfold a head Soft.pay
    apply avg_mono
    intro z
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hc.gx.range z).1 (hc.gy.range z).2) (raw_nn _ _ _ _)
  have h3 : Real.sqrt (avg p F)*D≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,Real.sq_sqrt hf.1,one_pow]
    exact half_square hf _
  have h4 : 0≤a r t p b c := avg_nonneg
    (fun z => mul_nonneg (mul_nonneg (hc.gx.range z).1 (hc.gy.range z).1) (raw_nn _ _ _ z)) _
  change _≤2*(L^2*(1-L)^2)
  linarith only [mul_le_mul_of_nonneg_left h1 h4,
    mul_le_mul_of_nonneg_right h2 (mul_nonneg hp (sq_nonneg (1-L))),
    mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg L) (sq_nonneg (1-L)))]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.OneHigh
