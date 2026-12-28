import PetalRegions
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {s h x z m c : ℝ} {b : Band} {d : Cert}

lemma den_pos (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ≤ 1) : 0 < denum c x :=
  mul_pos (by linarith [hc.2]) (by linarith only [cp hc hx,hx])

lemma mid_le (hd : d.valid=true) (hm : m ∈ Set.Icc b.a b.d) (hu : unitMass x z ≤ m) :
    mid b d x z ≤ m := by
  obtain ⟨_,_,ht,_⟩ := Cert.props hd
  unfold mid
  linarith only [mul_le_mul_of_nonneg_left hm.1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hu ht.1]

lemma major_lower (hd : d.valid=true) (hm : m ∈ Set.Icc b.a b.d) (hu : unitMass x z ≤ m)
    (hc : b.c ∈ Set.Icc (0:ℝ) (1/2)) (hx : x ∈ Set.Ioc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (1-z^4)*(1-b.c*m)*(1-b.c*x)*(x+d.H^2*denum b.c x) ≤ major b d x z := by
  have he : 0 ≤ x+d.H^2*denum b.c x :=
    add_nonneg hx.1.le (mul_nonneg (sq_nonneg _) (den_pos hc hx.2).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (mid_le hd hm hu) hc.1) _)
      (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2))) (cp hc hx.2).le) he

lemma eval_bound (hd : d.valid=true) (hr : 0 ≤ result b d s h x z)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1) (hg : 0 < gain s h)
    (hm : m ∈ Set.Icc b.a b.d) (hc : b.c ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hu : unitMass x z ≤ m)
    (hv : unitMass x z ≤ h + price s h * fee x z) :
    gain s h * major b d x z ≤ target*(1-b.c*h)*normal b d x := by
  have hp := low_pos hs hh
  obtain ⟨ha,hb,_,ht⟩ := Cert.props hd
  have h0 : 0 < normal b d x := mul_pos (mul_pos (by norm_num) ht) (den_pos hc hx.2)
  have he : low s h*unitMass x z ≤ low s h*h+tax s h*fee x z := by
    have he := mul_le_mul_of_nonneg_left hv hp.le
    rw [mul_add,←mul_assoc,price,mul_div_cancel₀ _ hp.ne'] at he
    exact he
  have h1 := mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg hg.le h0.le) ha)
  have h2 := mul_le_mul_of_nonneg_left (hu.trans hm.2)
    (mul_nonneg (mul_nonneg (mul_nonneg hg.le h0.le) hp.le) hb)
  apply le_of_mul_le_mul_left _ hp
  unfold result at hr
  linarith only [h1,h2,hr]

lemma tangent {A B H F x : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F)
    (ht : B*(x+H^2*F) ≤ A*(2*H*F)) : x*B^2 ≤ F*A^2 := by
  linarith only [mul_le_mul_of_nonneg_left ht hb,mul_nonneg hf (sq_nonneg (A-H*B))]

lemma fits_bound (hd : d.valid=true) (hr : 0 ≤ result b d s h x z)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1) (hg : 0 < gain s h)
    (hm : m ∈ Set.Icc b.a b.d) (hm' : m ≤ 1) (hc : b.c ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hu : unitMass x z ≤ m) (hv : unitMass x z ≤ h + price s h * fee x z) :
    (x*(1-z^4)*(gain s h*(1-b.c*m)))^2 ≤ up b.c x * (target*(1-b.c*h))^2 := by
  have h1 := eval_bound hd hr hs hh hg hm hc hx hu hv
  have h2 := (mul_le_mul_of_nonneg_left (major_lower hd hm hu hc hx hz) hg.le).trans h1
  rw [←mul_assoc,normal] at h2
  have h3 := tangent (mul_nonneg hg.le
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2)) (cp hc hm').le)
      (cp hc hx.2).le)) (den_pos hc hx.2).le h2
  rw [up_form hc hx.2,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (cp hc hx.2) _)]
  unfold denum at h3
  linarith only [mul_le_mul_of_nonneg_left h3 hx.1.le]

theorem fit_law (hs : s ∈ Set.Ioo (2/3:ℝ) 1) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (hg : 0 < gain s h) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    ∃ c ∈ Set.Icc (0:ℝ) (1/2), Fits s h m c := by
  obtain ⟨b,t,hb,hc,ht⟩ := root_band hm
  refine ⟨b.c,hc,?_⟩
  intro x hx z hz hu hv
  rcases hz.2.eq_or_lt with he|he
  · rw [he]
    norm_num
    exact mul_nonneg (up_ok hc ⟨hx.1.le,hx.2⟩).1 (sq_nonneg _)
  obtain ⟨d,hd,hr⟩ := in_tree (root_has ⟨hs.1,hs.2.le⟩ hh hx ⟨hz.1,he⟩) ht
  exact fits_bound hd hr ⟨by linarith [hs.1],hs.2⟩ ⟨hh.1.le,hh.2⟩ hg hb hm.2 hc hx hz hu hv

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Petal
