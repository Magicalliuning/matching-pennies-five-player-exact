import PairMix

/-! Removing any pair leaves five responses. Even a further joint
mixture on two of the remaining players is allowed in this test. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {t u : Tab} {p : Bias} {d e : Axis} {g : Kernel}

lemma Ignores.change (h : Ignores g d) (p : Bias) (r : I) :
    avg (Function.update p d r) g = avg p g := by
  have he (b : Bool) : pin (Function.update p d r) d b = pin p d b := by simp [pin]
  rw [avg_split (Function.update p d r) d,he,he,pin_relabel p d false g h,
    pin_relabel p d true g h]
  ring

lemma raw_ignores (t : Tab) (d : Axis) (b : Bool) : Ignores (raw t b d.valᶜ) d := by
  intro x y he
  apply raw_sees
  intro i hi e hie
  exact he _ (fun heq => (Finset.mem_compl.mp hi) (heq ▸ hie))

lemma copy_factor (t : Tab) (d : Axis) (b : Bool) (z : Roll) :
    win (copyAt t d) b z = lamp d b z * raw t b d.valᶜ z := by
  have hd : Disjoint d.val d.valᶜ :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h
  unfold win
  rw [←Finset.union_compl d.val,Finset.prod_union hd]
  congr 1
  · have h (i : Player) (hi : i ∈ d.val) :
        face b (output (copyAt t d) i z) = lamp d b z := by
      rw [copyAt_in t hi]
      cases b <;> cases he : z d <;> simp [face,lamp,he]
    rw [Finset.prod_congr rfl h,Finset.prod_const,d.property]
    cases h : z d <;> cases b <;> norm_num [lamp,h]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [output,copyAt,Finset.mem_compl.mp hi]

lemma copy_pay (t : Tab) (p : Bias) (d : Axis) (b : Bool) (r : I) :
    winMass (copyAt t d) b (Function.update p d r) = prob r b * avg p (raw t b d.valᶜ) := by
  have hg : Uses ({d} : Finset Axis)ᶜ (raw t b d.valᶜ) :=
    fun x y he => raw_ignores _ _ _ _ _ (fun e he' => he e (by simp [he']))
  unfold winMass
  rw [funext (copy_factor t d b),
    (lamp_uses d b).indep hg (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h),
    lamp_mass,Function.update_self,(raw_ignores t d b).change]

def MixAway (d : Axis) (t u : Tab) (p : Bias) (s : I) (b : Bool) :=
  linear (avg p (raw u b d.valᶜ)) (avg p (raw t b d.valᶜ)) s

theorem two_swaps (h : ∀ i ∉ d.val, i ∉ e.val → t i = u i) (p : Bias) (s r : I) :
    min ((r:ℝ) * MixAway d t u p s true) ((1-(r:ℝ)) * MixAway d t u p s false) ≤ value 7 := by
  have ho : Outside e (copyAt t d) (copyAt u d) := by
    intro i hi
    by_cases hd : i ∈ d.val
    · funext z; simp [copyAt,hd]
    · funext z; simp [copyAt,hd,h i hd hi]
  let q := Function.update p d r
  have hh := pair_mix ho q s
  change min (linear (winMass (copyAt u d) true q) (winMass (copyAt t d) true q) s)
    (linear (winMass (copyAt u d) false q) (winMass (copyAt t d) false q) s) ≤ _ at hh
  unfold q at hh
  rw [copy_pay,copy_pay,copy_pay,copy_pay] at hh
  unfold MixAway linear
  simp only [linear,prob,Bool.false_eq_true,↓reduceIte] at hh
  convert hh using 2 <;> ring

lemma MixAway.nn (d : Axis) (t u : Tab) (p : Bias) (s : I) (b : Bool) :
    0 ≤ MixAway d t u p s b :=
  add_nonneg (mul_nonneg s.property.1 (avg_nonneg (fun _ =>
      Finset.prod_nonneg fun _ _ => (face_range _ _).1) _))
    (mul_nonneg (sub_nonneg.mpr s.property.2) (avg_nonneg (fun _ =>
      Finset.prod_nonneg fun _ _ => (face_range _ _).1) _))

lemma no_margin {A B v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ r : I, min ((r:ℝ)*A) ((1-(r:ℝ))*B) ≤ v) :
    A*B ≤ v*(A+B) := by
  rcases (add_nonneg ha hb).eq_or_lt with hh|hh
  · rw [←hh,mul_zero,show A=0 by linarith,zero_mul]
  let r : I := ⟨B/(A+B),div_nonneg hb hh.le,(div_le_one hh).mpr (by linarith)⟩
  have he : (1-(r:ℝ))*B = (r:ℝ)*A := by
    change (1-B/(A+B))*B=B/(A+B)*A
    field_simp
    ring
  have hu := h r
  rw [he,min_self] at hu
  change B/(A+B)*A ≤ v at hu
  rwa [div_mul_eq_mul_div,mul_comm B,div_le_iff₀ hh] at hu

theorem pair_trade (h : ∀ i ∉ d.val, i ∉ e.val → t i = u i)
    (p : Bias) (s : I) (b : Bool) :
    MixAway d t u p s b * MixAway d t u p s (!b) ≤
      value 7 * (MixAway d t u p s b + MixAway d t u p s (!b)) := by
  have hh := no_margin (MixAway.nn d t u p s true) (MixAway.nn d t u p s false)
    (two_swaps h p s)
  cases b
  · rw [mul_comm (MixAway _ _ _ _ _ _),add_comm]
    exact hh
  · exact hh

lemma pair_trade_strict {A B v r : ℝ} (ha : 0 < A) (hb : 0 ≤ B)
    (h : A*B ≤ v*(A+B)) (h1 : v ≤ r*A) : (1-r)*B ≤ v := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_right h1 hb]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
