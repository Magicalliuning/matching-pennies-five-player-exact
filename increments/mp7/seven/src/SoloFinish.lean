import SoloApply
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {k L t u h x y a d R z : ℝ} {hard : Bool}
  {p : Bias} {v : Tab} {S : Team} {b : Bool} {F G : Kernel}

lemma affine_bound (hx : 0<x) (hy : 0<y) (hh : h ∈ Set.Icc (0:ℝ) (x*y))
    (h0 : (8*(x*y)*dark x y 0)*z ≤ Petal.target*promise x y a d 0)
    (h1 : (8*(x*y)*dark x y (x*y))*z ≤ Petal.target*promise x y a d (x*y)) :
    (8*(x*y)*dark x y h)*z ≤ Petal.target*promise x y a d h := by
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  unfold dark promise at *
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hh.2),mul_le_mul_of_nonneg_left h1 hh.1]

lemma affluent (hx : 0<x) (hy : 0<y) (hh : h ∈ Set.Icc (0:ℝ) (x*y))
    (h0 : 0 < promise x y a d 0) (h1 : 0 < promise x y a d (x*y)) :
    0 < promise x y a d h := by
  apply pos_of_mul_pos_right _ (mul_pos hx hy).le
  unfold promise at *
  rcases hh.1.eq_or_lt with e|e
  · rw [←e];exact mul_pos (mul_pos hx hy) h0
  linarith only [mul_nonneg (sub_nonneg.mpr hh.2) h0.le,mul_pos e h1]

lemma price_test (hc : Choice k L t u hard) (hx : x=1-t) (hy : y=1-u)
    (hs : h ∈ Set.Ioc (0:ℝ) (x*y))
    (hm : 1-u^2/L ≤ avg p F) (hm' : avg p F ∈ Set.Icc (0:ℝ) 1)
    (hn' : avg p G ∈ Set.Icc (0:ℝ) 1) (hz : z^2 ≤ power (rat k L u) (avg p F) *
      power (rat k L t) (avg p G)) :
    8*(x*y)*dark x y h*z ≤ Petal.target*promise x y (rat k L u) (rat k L t) h := by
  have h1 : 0 < x := by rw [hx];exact sub_pos.mpr hc.tt.2
  have h2 : 0 < y := by rw [hy];exact sub_pos.mpr hc.ut.2
  have hr : x*y=1-L := by rw [hc.base,hx,hy];unfold rim;ring
  have h0 : 0 < Petal.target := by norm_num [Petal.target]
  have h3 := hc.u_pos
  have h4 := hc.t_pos
  apply affine_bound h1 h2 ⟨hs.1.le,hs.2⟩
  · rw [show dark x y 0=L by unfold dark span;rw [hr];ring,
      show promise x y (rat k L u) (rat k L t) 0=(1+rat k L u)*(1+rat k L t) by
        simp [promise],hr]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans
      (square_first h3 h4 hm' hn' (first_raw hc))
  · rw [hc.dark_eq hx hy,hc.priced hx hy h1 h2,hr]
    have ht := hc.kt.1
    have hl := hc.lt.1
    apply le_of_sq_le_sq _ (by unfold endval;positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans (last_raw hc hm' hn' hm)

theorem Study.stop (H : Study p v S b F G x y h)
    (hc : Choice k (span x y) (1-x) (1-y) hard) : False := by
  let t := 1-x
  let u := 1-y
  let L := span x y
  let a := rat k L u
  let d := rat k L t
  let D := promise x y a d h
  let A := head v p b S F G
  let B := back v p b S
  let Z := 16*A*B
  have hm := Soft.avg_unit p (binary_unit H.Xunit)
  have hn := Soft.avg_unit p (binary_unit H.Yunit)
  have hx : x=1-t := by unfold t;ring
  have hy : y=1-u := by unfold u;ring
  have ha : 0 < a := hc.u_pos
  have hd : 0 < d := hc.t_pos
  have h1 := H.valid.xpos.1
  have h2 := H.valid.ypos.1
  have hh : 0 < D := by
    apply affluent h1 h2 ⟨H.valid.hpos.1.le,H.valid.hpos.2⟩
    · simp only [promise,zero_mul,sub_zero]
      positivity
    · rw [hc.priced hx hy h1 h2];unfold endval
      have hk := hc.kt.1
      have hl := hc.lt.1
      positivity
  have h3 : 1-u^2/L ≤ avg p F := H.valid.left
  have h4 : 1-t^2/L ≤ avg p G := by
    have he : span y x=L := by unfold L span;ring
    have hr := H.valid.right
    rw [floor,he] at hr
    exact hr
  have he := H.bound (hc.legal ⟨h3,hm.2⟩ ⟨h4,hn.2⟩) hh.le
  have h5 := price_test hc hx hy H.valid.hpos h3 hm hn he
  have h6 : 128*value 7^2=8*(x*y)*dark x y h*Z := by
    rw [sq]
    conv_lhs => arg 2;arg 1;rw [H.valid.front]
    conv_lhs => arg 2;arg 2;rw [H.valid.back]
    unfold Z A B
    ring
  have h7 : 128*value 7^2 ≤ Petal.target := by
    apply le_of_mul_le_mul_right _ hh
    rw [h6]
    change 8*(x*y)*dark x y h*(Z*D) ≤ Petal.target*D at h5
    rwa [mul_assoc (8*(x*y)*dark x y h)]
  exact (lt_trans (by norm_num [Petal.target] : Petal.target<6191442904430897288/(10:ℝ)^19)
    necessary_product).not_ge h7

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
