import LowEnvelope
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {b c : Bool} {w : ℝ} {i : Player}
  {F G : Kernel} {S : Team}

lemma premium_bound (p : Bias) (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G) :
    Solo.Envelope p (premium F G) (high (avg p F) (avg p G)) := by
  have hm := Soft.avg_unit p (binary_unit hf)
  have hn := Soft.avg_unit p (binary_unit hg)
  intro D hD
  have hp := Soft.avg_unit p hD
  have hh (z : Roll) :
      0 ≤ pair (premium F G) D z ∧ pair (premium F G) D z ≤ 4*D z ∧
      pair (premium F G) D z≤D z+3*pair F G z := by
    have ht := hD z
    unfold premium pair
    rcases hf z with h|h <;> rcases hg z with e|e <;> simp only [h,e] <;>
      refine ⟨?_,?_,?_⟩ <;> linarith only [ht.1,ht.2]
  apply upper_cost hm hn (avg_nonneg (fun z => (hh z).1) _) hp.1 _ _ hp.2
  · rw [←avg_left]
    exact avg_mono p (fun z => (hh z).2.1)
  rw [mul_assoc 3,←hi,←avg_left,←avg_add]
  exact avg_mono p (fun z => (hh z).2.2)

lemma saving_bound (p : Bias) (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G) :
    Solo.Envelope p (saving F G) (low (avg p F) (avg p G)) := by
  have hm := Soft.avg_unit p (binary_unit hf)
  have hn := Soft.avg_unit p (binary_unit hg)
  intro D hD
  have hp := Soft.avg_unit p hD
  have hh (z : Roll) :
      0 ≤ pair (saving F G) D z ∧ pair (saving F G) D z ≤ D z ∧
      pair (saving F G) D z≤2/5*D z+3/5*((1-F z)*(1-G z)) ∧
      pair (saving F G) D z≤(1-G z)-3/5*(F z-pair F G z) := by
    have ht := hD z
    unfold pair saving
    rcases hf z with h|h <;> rcases hg z with e|e <;> simp only [h,e] <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ht.1,ht.2]
  apply lower_cost hm hn (avg_nonneg (fun z => (hh z).1) _) hp.1
    (avg_mono p fun z => (hh z).2.1)
  · rw [←Solo.complement p hi,←avg_law]
    exact avg_mono p (fun z => (hh z).2.2.1)
  have he : (1-3/5*avg p F)*(1-avg p G)=
      (1-avg p G)-3/5*(avg p F-avg p (pair F G)) := by rw [hi];ring
  rw [he,←avg_compl p G,←avg_sub,←avg_left,←avg_sub]
  exact avg_mono p (fun z => (hh z).2.2.2)

lemma premium_identity (t : Tab) (p : Bias) (b : Bool) (S : Team) (F G : Kernel) :
    Soft.pay t p b S (premium F G) = avg p (raw t b S) + 3*Solo.head t p b S F G := by
  unfold Soft.pay
  have he (z : Roll) : premium F G z * raw t b S z=raw t b S z+3*(pair F G z*raw t b S z) := by
    unfold premium;ring
  rw [funext he,avg_add,avg_left];rfl

lemma saving_identity (t : Tab) (p : Bias) (b : Bool) (S : Team) (F G : Kernel) :
    Soft.pay t p (!b) S (saving F G)=back t p b S - 3/5*crossPay t p b S F -
      crossPay t p b S G + 3/5*crossPay t p b S (pair F G) := by
  let W := raw t (!b) S
  have he (z : Roll) : saving F G z * W z =
      W z-3/5*(F z*W z)-G z*W z+3/5*(pair F G z*W z) := by
    unfold saving pair;ring
  change avg p (fun z => saving F G z * W z)=_
  rw [funext he,avg_add,avg_sub,avg_sub,avg_left,avg_left]
  rfl

theorem enhanced (t : Tab) (p : Bias) (b : Bool) (hc : S.card=4)
    (hf : ∀ z, F z=0 ∨ F z=1) (hg : ∀ z, G z=0 ∨ G z=1)
    (hi : avg p (pair F G)=avg p F*avg p G)
    (hu : Uses (internal S)ᶜ F) (hv : Uses (internal S)ᶜ G) :
    16*(avg p (raw t b S) + 3*Solo.head t p b S F G)*
      (back t p b S - 3/5*crossPay t p b S F - crossPay t p b S G +
        3/5*crossPay t p b S (pair F G)) ≤ 1 := by
  have hm := Soft.avg_unit p (binary_unit hf)
  have hn := Soft.avg_unit p (binary_unit hg)
  have h1 : Uses (internal S)ᶜ (premium F G) := by
    intro x y he
    unfold premium pair
    rw [hu _ _ he,hv _ _ he]
  have h2 : Uses (internal S)ᶜ (saving F G) := by
    intro x y he
    unfold saving
    rw [hu _ _ he,hv _ _ he]
  have h3 := (two_sides (premium_bound p hf hg hi) (nonneg_high _ _) h1
    (saving_bound p hf hg hi) (nonneg_low _ hn.2) h2 hc t b).trans (low_price hm hn)
  rw [premium_identity,saving_identity] at h3
  exact le_of_sq_le_sq (by simpa only [one_pow] using h3) zero_le_one

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Channel
