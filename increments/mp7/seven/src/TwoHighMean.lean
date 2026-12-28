import TwoHighWeights
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {r : Triangle} {t : Tab} {b : Bool} {F G : Kernel}
  {s x y z m n v' h k l D K M w : ℝ}

lemma pay_plus (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (F G : Kernel) :
    Soft.pay t p b r.teamᶜ (plusW F G)=
      3*avg p (raw t b r.teamᶜ)+5*head t p b r.teamᶜ F G := by
  unfold Soft.pay
  have h (z : Roll) : plusW F G z * raw t b r.teamᶜ z=
      3*raw t b r.teamᶜ z +5*(pair F G z*raw t b r.teamᶜ z) := by unfold plusW;ring
  rw [funext h,avg_law];rfl

lemma pay_minus (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (F G : Kernel) :
    Soft.pay t p (!b) r.teamᶜ (minusW F G)=
      3*back t p b r.teamᶜ-crossPay t p b r.teamᶜ F-crossPay t p b r.teamᶜ G := by
  unfold Soft.pay
  have h (z : Roll) : minusW F G z * raw t (!b) r.teamᶜ z=
      3*raw t (!b) r.teamᶜ z - F z*raw t (!b) r.teamᶜ z-G z*raw t (!b) r.teamᶜ z := by
    unfold minusW;ring
  rw [funext h,avg_sub,avg_sub,avg_left];rfl

lemma first_weight (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    3*avg p (raw t b r.teamᶜ)+5*a r t p b (!b) ≤
      factor p (Channel.L r t b (!b)) (Channel.R r t b (!b))*rest t p b r.team^2 := by
  have h := mode r ht b (!b)
  have hi : Uses (internal r.teamᶜ)ᶜ (plusW (Channel.L r t b (!b)) (Channel.R r t b (!b))) := by
    intro x y he
    unfold plusW Channel.L Channel.R pair
    rw [h.private.1 x y he,h.private.2 x y he]
  have hh := push (r:=r) (plusW_bound p h.gx.1 h.gy.1 (h.independent p))
    (scale_pos _).le hi t b
  rw [pay_plus] at hh
  exact hh

lemma second_weight (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    3*back t p b r.teamᶜ-u r t p b (!b)-v r t p b (!b) ≤
      9/factor p (Channel.L r t b (!b)) (Channel.R r t b (!b))*(1-rest t p b r.team)^2 := by
  have h := mode r ht b (!b)
  have hi : Uses (internal r.teamᶜ)ᶜ (minusW (Channel.L r t b (!b)) (Channel.R r t b (!b))) := by
    intro x y he
    unfold minusW Channel.L Channel.R
    rw [h.private.1 x y he,h.private.2 x y he]
  have hh := push (r:=r) (minusW_bound p h.gx.1 h.gy.1 (h.independent p))
    (div_nonneg (by norm_num) (scale_pos _).le) hi t (!b)
  rw [pay_minus,rest_flip _ _ _ r.team_card] at hh
  exact hh

lemma raw_less (r : Triangle) (t : Tab) (p : Bias) (b : Bool) :
    avg p (raw t b r.teamᶜ)≤rest t p b r.team^2 := by
  have hc : r.teamᶜ.card=4 := by rw [Finset.card_compl,r.team_card];rfl
  exact le_of_sq_le_sq ((group_first t p b _).trans
    (prod_four hc (fun _ => avg_nonneg (fun _ => (face_range _ _).1) _))) (sq_nonneg _)

lemma a_less (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    a r t p b c ≤ avg p (raw t b r.teamᶜ) := by
  have hh := mode r ht b c
  exact avg_mono _ fun z => mul_le_of_le_one_left (raw_nn t b r.teamᶜ z)
    (mul_le_one₀ (hh.gx.range z).2 (hh.gy.range z).1 (hh.gy.range z).2)

lemma u_less (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    u r t p b c≤back t p b r.teamᶜ ∧ v r t p b c≤back t p b r.teamᶜ := by
  have hh := mode r ht b c
  exact ⟨avg_mono _ fun z => mul_le_of_le_one_left (raw_nn t (!b) r.teamᶜ z) (hh.gx.range z).2,
    avg_mono _ fun z => mul_le_of_le_one_left (raw_nn t (!b) r.teamᶜ z) (hh.gy.range z).2⟩

theorem charge (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    (3*a r t p b b+5*a r t p b (!b))*
      (3*back t p b r.teamᶜ-u r t p b (!b)-v r t p b (!b))≤
    9*rest t p b r.team^2*(1-rest t p b r.team)^2 := by
  have h1 := first_weight r ht p b
  have h2 := second_weight r ht p b
  have hh : 3*a r t p b b+5*a r t p b (!b) ≤
      factor p (Channel.L r t b (!b)) (Channel.R r t b (!b))*rest t p b r.team^2 :=
    le_trans (by linarith only [a_less r ht p b b]) h1
  obtain ⟨hu,hv⟩ := u_less r ht p b (!b)
  have hb : 0≤back t p b r.teamᶜ := avg_nonneg (fun _ => raw_nn _ _ _ _) _
  have hp : 0<factor p (Channel.L r t b (!b)) (Channel.R r t b (!b)) := scale_pos _
  refine (mul_le_mul hh h2 (by linarith only [hu,hv,hb]) (by positivity)).trans_eq ?_
  field_simp


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TwoHigh
