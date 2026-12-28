import ChannelLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w d x y h s : ℝ} {b c : Bool}
  {F G : Kernel} {S : Team}

def either (r : Triangle) (t : Tab) (p : Bias) (b c : Bool) :=
  u r t p b c+v r t p b c-jointPay r t p b c

lemma either_mono (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    either r t p b (!b) ≤ either r t p b b := by
  unfold either u v jointPay crossPay Soft.pay
  rw [←avg_add,←avg_sub,←avg_add,←avg_sub]
  apply avg_mono
  intro z
  obtain ⟨hl,hr⟩ := LR r ht b (!b) z
  have h1 := (mode r ht b (!b)).gy.range z
  have h2 := (mode r ht b b).gx.range z
  have hh : 0≤(1-R r t b (!b) z)*(1-L r t b (!b) z)-
      (1-R r t b b z)*(1-L r t b b z) :=
    sub_nonneg.mpr (mul_le_mul (sub_le_sub_left hr _) (sub_le_sub_left hl _)
      (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h1.2))
  simp only [pair]
  linarith only [mul_nonneg hh (raw_nn t (!b) r.teamᶜ z)]

lemma Booking.common (H : Booking r t p b x y s) (e : Entries r t p b x y d) :
    either r t p b (!b) ≤ s*back t p b r.teamᶜ := by
  have h0 := (gauge_cap p r b (either_mono r e.adm p b)).1
  apply le_trans h0
  have h1 : gauge p r b (either r t p b)=gauge p r b (u r t p b)+
      gauge p r b (v r t p b)-gauge p r b (jointPay r t p b) := by
    unfold gauge linear either;ring
  rw [h1,H.bright,H.dull]
  linarith only [H.fee]

lemma Booking.second (H : Booking r t p b x y s) (e : Entries r t p b x y d) :
    ∃ z, z ∈ Set.Icc (0:ℝ) (x*s) ∧ v r t p b (!b)=z*back t p b r.teamᶜ := by
  have hv : v r t p b (!b)≤v r t p b b :=
    avg_mono p (fun z => mul_le_mul_of_nonneg_right (LR r e.adm b (!b) z).2 (raw_nn _ _ _ z))
  have h0 : 0≤v r t p b (!b) := avg_nonneg
    (fun z => mul_nonneg ((mode r e.adm b (!b)).gy.range z).1 (raw_nn _ _ _ z)) _
  refine ⟨_,⟨div_nonneg h0 H.bpos.le,(div_le_iff₀ H.bpos).mpr ?_⟩,
    (div_mul_cancel₀ _ H.bpos.ne').symm⟩
  rw [←H.dull]
  exact (gauge_cap p r b hv).1

lemma average_le (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    averageT r t p b ≤ avg p (raw t b r.teamᶜ) := by
  have hh (c : Bool) : a r t p b c ≤ avg p (raw t b r.teamᶜ) := by
    have h := mode r ht b c
    unfold a head Soft.pay
    apply avg_mono
    intro z
    exact mul_le_of_le_one_left (raw_nn _ _ _ _)
      (mul_le_one₀ (h.gx.range z).2 (h.gy.range z).1 (h.gy.range z).2)
  exact (gauge_lower hh p r b).trans_eq (gauge_average _ _ _ _ fun _ => rfl)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
