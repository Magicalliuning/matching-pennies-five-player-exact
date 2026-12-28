import PetalTilt
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {x y a u v m c s h : ℝ} {p : Bias} {t : Tab} {i j : Player} {S U : Team}
  {b : Bool} {g : Kernel}

lemma dark_cost (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Icc (0:ℝ) 1)
    (h1 : u ≤ x) (h2 : u ≤ x-c*(m+x-1)) (hu : 0 ≤ u)
    (hy : x^2 ≤ cut c x ^ 2 * y) : u^2 ≤ y*(1-c*m)^2 := by
  have hw : cut c x*u ≤ x*(1-c*m) := by
    unfold cut
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg
      (show 0 ≤ 1-c by linarith [hc.2]) (sub_nonneg.mpr hx.2)),
      mul_le_mul_of_nonneg_left h2 hx.1]
  apply le_of_mul_le_mul_left _ (pow_pos (cut_pos hc hx.1) 2)
  rw [←mul_pow,←mul_assoc]
  exact (pow_le_pow_left₀ (mul_nonneg (cut_pos hc hx.1).le hu) hw 2).trans
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right hy (sq_nonneg _))

lemma dim_fee (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1)
    (p : Bias) (b : Bool) (hi : U ⊆ nbrs i) :
    (avg p (fun z => Soft.rebate 1 c g z*beam i (!b) U z))^2 ≤
      comparison (shift p b c hc) i (!b) U * (1-c*avg p g)^2 := by
  apply dark_cost hc (Soft.cmp_in p (!b) i U) _ _ _ (dim _ _ _ _ hc)
  · rw [←beam_mass p _ hi]
    apply avg_mono
    intro z
    exact mul_le_of_le_one_left (beam_range _ _ _ _).1 (sub_le_self _ (mul_nonneg hc.1 (hg z).1))
  · rw [←beam_mass p _ hi,←avg_add,←avg_one p,←avg_sub,←avg_left,←avg_sub]
    apply avg_mono
    intro z
    rw [Soft.rebate,avg_one]
    linarith only [mul_nonneg hc.1 (mul_nonneg (sub_nonneg.mpr (hg z).2)
      (sub_nonneg.mpr (beam_range i (!b) U z).2))]
  · exact avg_nonneg (fun z => mul_nonneg (cp hc (hg z).2).le (beam_range i (!b) U z).1) _

def target : ℝ := 619/1000
def Fits (s h m c : ℝ) : Prop :=
  ∀ x ∈ Set.Ioc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, x*(1-z^4) ≤ m →
    x*(1-z^4) ≤ h+price s h*fee x z →
    (x*(1-z^4)*(gain s h*(1-c*m)))^2 ≤ up c x * (target*(1-c*h))^2

lemma Data.mass_eq (H : Data p t i S b g s h) :
    128*(value 7)^2 = 16*gain s h*Soft.pay t p b S g*avg p (raw t (!b) S) := by
  rw [sq,H.front]
  conv_lhs => arg 2;arg 2;rw [← H.front,H.back]
  unfold gain
  ring

lemma Data.pos_gain (H : Data p t i S b g s h) : 0 < gain s h := by
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have ha : 0 ≤ Soft.pay t p b S g :=
    avg_nonneg (fun z => mul_nonneg (H.unit z).1 (raw_nn _ _ _ z)) _
  by_contra! hn
  have ht := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤16 by norm_num) hn) ha) H.pos.le
  rw [←H.mass_eq] at ht
  exact ht.not_gt (by positivity)

lemma Data.up_fee (H : Data p t i S b g s h) (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hF : Fits s h (avg p g) c) (hu : U ⊆ S) :
    bill p i b U g ^ 2 ≤ comparison (shift p b c hc) i b U *
      (target*(1-c*h)/(gain s h*(1-c*avg p g)))^2 := by
  obtain ⟨hb,hl⟩ := bill_ok p b (hu.trans (neighbors H.out)) H.unit
  have hp := Soft.cmp_in p b i U
  rcases hp.1.eq_or_lt with e|e
  · rw [le_antisymm (hb.2.trans e.ge) hb.1,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (Soft.cmp_in _ _ _ _).1 (sq_nonneg _)
  obtain ⟨z,hz,he⟩ := gap_root e hb
  have hs := H.bill_fee hu hz he
  rw [he] at hl hs ⊢
  have ha := hF _ ⟨e,hp.2⟩ z hz hl hs
  have h0 := mul_pos H.pos_gain (cp hc (Soft.avg_unit p H.unit).2)
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos h0 _),←mul_pow]
  exact ha.trans (mul_le_mul_of_nonneg_right (raise _ _ _ _ hc) (sq_nonneg _))

theorem Data.close (H : Data p t i S b g s h) (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hF : Fits s h (avg p g) c) : 128*(value 7)^2 ≤ target := by
  let A := Soft.pay t p b S g
  let B := avg p (raw t (!b) S)
  let q := shift p b c hc
  let y := Soft.level t p q b S i
  let m := avg p g
  have hp : 0 < 1-c*h := cp hc H.h_unit.2
  have hm : 0 < 1-c*m := cp hc (Soft.avg_unit p H.unit).2
  have hx := mul_pos H.pos_gain hm
  have hu : Uses (star i) (Soft.rebate 1 c g) := by
    intro x y he
    unfold Soft.rebate
    rw [H.uses x y he]
  have hn : 0 < target := by norm_num [target]
  have h1 : A ≤ target*(1-c*h)/(gain s h*(1-c*m))*y^2 :=
    Soft.bound H.adm H.out H.four H.uses (div_pos (mul_pos hn hp) hx).le
      (fun _ h => H.up_fee hc hF h)
  have h2 := Soft.bound H.adm H.out H.four hu hm.le (b:= !b) (p:=p) (q:=q)
    (fun _ h => dim_fee hc H.unit _ _ (h.trans (neighbors H.out)))
  have h3 := Soft.level_both t p q b H.out H.four
  have he : Soft.pay t p (!b) S (Soft.rebate 1 c g)=(1-c*h)*B := by
    unfold Soft.pay Soft.rebate
    simp only [sub_mul,one_mul,mul_assoc,avg_sub,avg_left]
    have he' := H.pay
    unfold Soft.pay at he'
    rw [he']
  rw [he,h3] at h2
  change (1-c*h)*B ≤ (1-c*m)*(1-y)^2 at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ hx] at h1
  have h4 := mul_le_mul h1 h2 (mul_nonneg hp.le H.pos.le)
    (mul_nonneg (mul_nonneg hn.le hp.le) (sq_nonneg _))
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨Soft.level_nn _ _ _ _ _ i,
    sub_nonneg.mp (h3 ▸ Soft.level_nn _ _ _ _ _ i)⟩
  have h5 : (y*(1-y))^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀
    (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) (by linarith only [sq_nonneg (2*y-1)]) 2
  rw [H.mass_eq]
  change 16*gain s h*A*B ≤ target
  apply le_of_mul_le_mul_right _ (mul_pos hp hm)
  linarith only [h4,mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg hn.le hp.le) hm.le)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
