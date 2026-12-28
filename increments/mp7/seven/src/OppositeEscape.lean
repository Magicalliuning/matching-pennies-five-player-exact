import OppositeRate
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

lemma single_tax (ht : Least p t (value 7) w) (he : e∈live p) (hd : d≠e)
    (hc : ∀ z, Wins t p b z → z e=(!b) → z d=b) :
    side w b*winMass t b (pin p e (!b)) ≤ prob (p d) b*value 7 := by
  let q := pin p e (!b)
  have h0 : Gate t q b d.val (lamp d b) := by
    refine ⟨(lamp_uses _ _).weaken (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _⟩)),
      fun z => (lamp_range _ _ z).1,?_⟩
    intro z hz hh
    exact le_of_eq (by simp [lamp,hc z ⟨pin_unmass he hz,hh⟩ (support_pin_eq hz)])
  have hh := h0.first
  rw [lamp_mass,show q d=p d from Function.update_of_ne hd _ _] at hh
  have hf : Falls (!b) (raw t b d.valᶜ) := by
    simpa only [Bool.not_not] using raw_falls ht.admissible d.valᶜ (!b)
  have hu := hh.trans (mul_le_mul_of_nonneg_left (avg_tighter hf p e) (prob_nonneg _ _))
  linarith only [mul_le_mul_of_nonneg_left hu (side_pos ht.weight b).le,
    mul_le_mul_of_nonneg_left (ht.side_bound d b) (prob_nonneg (p d) b)]

theorem Arm.escape (ha : Arm r l d) (h : Live p t r b)
    (ht : Least p t (value 7) w) (hd : d∈live p) (hf : Forces t p d (!b)) :
    ∃ z, Wins t p b z ∧ z r.e=(!b) ∧ z d=(!b) := by
  obtain ⟨w',ht',h'⟩ := h.replace ht
  have hk := h.keep ht
  have hu := decorate_ok r ht.admissible b
  have hh : Forces (decorate r t b) p d (!b) :=
    fun z hz => hf z (no_extra ht hu hk hz)
  have h1 := ha.load h' (shaped _ ht.admissible b) ht' hd hh
  by_contra! hn
  apply h1.not_ge
  apply single_tax (d:=d) ht' h'.flex.1 (fun hz => ha.outer (hz ▸ r.in_team.2.1))
  intro z hz he
  have hx := hn z (no_extra ht hu hk hz) he
  cases b <;> cases hv : z d <;> simp [hv] at hx ⊢

lemma Arm.thin (ha : Arm r l d) (h : Live p t r b)
    (ht : Least p t (value 7) w) (hd : d∈live p) (hf : Forces t p d (!b)) :
    ∃ s, 0<s ∧ s≤1 ∧
      prob (p d) b * (1-frac r p b*s) < frac r p b * (1-s) ∧
      Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s := by
  obtain ⟨w',ht',h'⟩ := h.replace ht
  have hk := h.keep ht
  have hu := decorate_ok r ht.admissible b
  have hh : Forces (decorate r t b) p d (!b) :=
    fun z hz => hf z (no_extra ht hu hk hz)
  have e := entries ht.admissible h' ht'
  obtain ⟨s,H⟩ := e.booking (h'.strict ht')
  have h1 := ha.capacity h' (shaped _ ht.admissible b) ht' hd hh
  have hr : back (decorate r t b) p b r.teamᶜ=back t p b r.teamᶜ := by
    unfold back
    apply congrArg (avg p)
    funext z
    apply Finset.prod_congr rfl
    intro i hi
    have hn := Finset.mem_compl.mp hi
    have hv : i≠r.k := fun h => hn (by rw [h];simp [Triangle.team])
    simp [output,decorate,hv,hn]
  rw [hr,inv_prob] at h1
  have he := e.first
  rw [H.midX] at he
  refine ⟨s,H.range.1,H.range.2,?_,H⟩
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (sub_nonneg.mpr e.dv.2.le) H.bpos.le)
  unfold frac at h1 ⊢
  linarith only [h1,he,congrArg (fun v => prob (p d) b*v) he]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
