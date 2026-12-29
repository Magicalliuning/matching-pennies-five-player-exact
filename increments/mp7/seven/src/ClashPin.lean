import ClashPayment

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Opposition
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w s x y d N : ℝ}
    {e : Axis} {l : Player}

lemma price (S : Booking r t p b x y s)
    (E : Entries r t p b x y d) :
    (1-d)*(1-x*y*s)=J x y s := by
  have hh := E.first
  rw [S.midX,S.back] at hh
  apply mul_right_cancel₀ S.bpos.ne'
  unfold J
  linarith only [hh]

lemma retain (hd : 0<d) (hn : 0≤N) {Z : ℝ}
    (hp : Z≤39/625) (hh : value 7^2≤31/400*Z+(1-d)*N*value 7) :
    value 7/5000 < N := by
  by_contra! hu
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have he : (1-d)*N≤value 7/5000 := by linarith only [hu,mul_nonneg hd.le hn]
  linarith only [hh,hp,necessary_product,mul_le_mul_of_nonneg_right he hv.le]

theorem pin_floor (H : Live p t r b) (ht : Least p t (value 7) w)
    (hu : frac r p b ≤31/100) (ha : Arm r l e) (hd : e∈live p) :
    value 7/5000 < winMass t (!b) (pin p e b) := by
  obtain ⟨d,hh,h'⟩ := H.replace ht
  have E := entries ht.admissible h' hh
  obtain ⟨s,S⟩ := E.booking (h'.strict hh)
  have hc := cap S.xpos S.ypos ⟨large H ht S E,S.range.2⟩ hu (price S E)
  exact retain E.dv.1 (win_nonneg _ _ _) hc (pin_cost H ht ha hd hh S)

theorem product (H : Live p t r b) (ht : Least p t (value 7) w)
    (hc : Clashes p t r b e) : 31/100 < frac r p b := by
  obtain ⟨hd,hf,l,ha⟩ := hc
  by_contra! hu
  have hh := pin_floor H ht hu ha hd
  have he := hf.off hd
  rw [Bool.not_not] at he
  rw [he] at hh
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  linarith only [hv,hh]

theorem low_trigger (H : Live p t r b) (ht : Least p t (value 7) w)
    (hu : frac r p b≤31/100) : 0<v r t p b (!b) := by
  have h0 := (ArmVariance.point r ht.admissible p b (!b)).1
  by_contra! hh
  obtain ⟨_,_,hc,_⟩ := zero_many H ht (le_antisymm hh h0)
  exact hu.not_gt (product H ht hc)

def Guards (p : Bias) (t : Tab) :=
  ∀ (r : Triangle) (b : Bool), Live p t r b → frac r p b≤31/100 →
    0<v r t p b (!b) ∧
    (∀ e : Axis, ¬Clashes p t r b e) ∧
    ∀ (l : Player) (e : Axis), Arm r l e → e∈live p →
      headPoly p t/5000 < winMass t (!b) (pin p e b)

theorem guards (ht : Least p t (value 7) w) : Guards p t := by
  intro r b H hu
  rw [ht.balancedH]
  exact ⟨low_trigger H ht hu,fun _ hc => hu.not_gt (product H ht hc),
    fun _ _ ha hd => pin_floor H ht hu ha hd⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
