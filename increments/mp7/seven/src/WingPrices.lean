import GateThreshold

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {F G : Kernel} {g : Gate} {A B C v : ℝ}

/-- Denominator-free condition for a fixed gate. -/
def Prices (v A B C : ℝ) : Prop :=
  v<A → v<B → if A*C≤v*B then (A-v)*(B-C)≤v*A
    else ((B-v)*A+v*(B+C))^3 ≤ 27*v^2*C*A*B^2

lemma normalize (ha : 0<A) (hb : 0<B) (h1 : v<A) (h2 : v<B) :
    Prices v A B C ↔ Test (v/A) (v/B) (C/B) := by
  have he : C/B≤v/A ↔ A*C≤v*B := by
    rw [div_le_div_iff₀ hb ha,mul_comm C]
  unfold Prices Test
  simp only [he,h1,h2,true_implies]
  split
  · have hl : (1-v/A)*(1-C/B)*(A*B)=(A-v)*(B-C) := by field_simp
    have hr : v/B*(A*B)=v*A := by field_simp
    rw [←hl,←hr,mul_le_mul_iff_of_pos_right (mul_pos ha hb)]
  have hl : (1-v/B+v/A*(1+C/B))*(A*B)=(B-v)*A+v*(B+C) := by field_simp
  have hr : 27*(v/A)^2*(C/B)*(A*B)^3=27*v^2*C*A*B^2 := by field_simp
  rw [←hl,←hr,mul_pow,mul_le_mul_iff_of_pos_right (pow_pos (mul_pos ha hb) 3)]

lemma price_iff (hv : 0<v) (ha : 0≤A) (hc : C∈Set.Icc (0:ℝ) B) :
    Prices v A B C ↔ ∀ s∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1,
      min (s^2*z*A) (shade B C s z) ≤ v := by
  by_cases h1 : v<A
  swap
  · have he : A≤v := le_of_not_gt h1
    refine iff_of_true (fun h => (h1 h).elim) (fun s hs z hz => min_le_of_left_le ?_)
    exact (mul_le_of_le_one_left ha (mul_le_one₀ (pow_le_one₀ hs.1 hs.2) hz.1 hz.2)).trans he
  by_cases h2 : v<B
  swap
  · have he : B≤v := le_of_not_gt h2
    refine iff_of_true (fun _ h => (h2 h).elim) (fun s hs z hz => min_le_of_right_le ?_)
    have hu : 0 ≤ 2*s-s^2 := by linarith only [hs.1,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    unfold shade
    linarith only [he,mul_nonneg (mul_nonneg hz.1 hu) (hc.1.trans hc.2),
      mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hz.2)) hc.1]
  have ha0 := hv.trans h1
  have hb0 := hv.trans h2
  rw [normalize ha0 hb0 h1 h2,test_iff
    ⟨div_pos hv ha0,(div_lt_one ha0).mpr h1⟩
    ⟨div_nonneg hc.1 hb0.le,(div_le_one hb0).mpr hc.2⟩
    ((div_le_one hb0).mpr h2.le) hb0 hv (div_mul_cancel₀ _ ha0.ne') (div_mul_cancel₀ _ hb0.ne'),
    div_mul_cancel₀ _ hb0.ne']

def Ladder (p : Bias) (F G : Kernel) (v : ℝ) : Prop :=
  ∀ x, 0<F x → ∀ d : I, let f := cut F G (price F G x) d
    Prices v (good p F f) (avg p G) (good p G f)

lemma good_range (p : Bias) (g : Gate) (hF : ∀ x, 0≤F x) :
    good p F g∈Set.Icc (0:ℝ) (avg p F) :=
  ⟨avg_nonneg (fun x => mul_nonneg (g x).property.1 (hF x)) p,
    avg_mono p fun x => mul_le_of_le_one_left (hF x) (g x).property.2⟩

theorem ladder_iff (hv : 0<v) (hF : ∀ x, 0≤F x) (hG : ∀ x, 0≤G x) :
    Ladder p F G v ↔ ∀ f : Gate, ∀ s∈Set.Icc (0:ℝ) 1, ∀ z∈Set.Icc (0:ℝ) 1,
      min (s^2*z*good p F f) (shade (avg p G) (good p G f) s z) ≤ v := by
  have hi (f : Gate) := price_iff hv (good_range p f hF).1 (good_range p f hG)
  constructor
  · intro H f s hs z hz
    rcases (good_range p f hF).1.eq_or_lt with he|he
    · rw [←he,mul_zero]
      exact min_le_of_left_le hv.le
    obtain ⟨x,hx,d,ha,hc⟩ := threshold hF hG he
    have hh := (hi _).mp (H x hx d) s hs z hz
    rw [ha] at hh
    apply le_trans _ hh
    apply min_le_min le_rfl
    unfold shade
    linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg s)
      (sub_nonneg.mpr hz.2))]
  intro H x _ d
  exact (hi _).mpr (H _)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
