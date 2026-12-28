import Curvature

/-! A finite, three-factor mixed Hölder bound for the vertex blocks of
the seven-player game. All averages below use the original binary dice. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {d : Axis}
abbrev Kernel := Roll → ℝ
def Ignores (f : Kernel) (d : Axis) : Prop :=
  ∀ x y : Roll, (∀ e ≠ d, x e = y e) → f x = f y
def ReadTwo (f g h : Kernel) : Prop := ∀ d, Ignores f d ∨ Ignores g d ∨ Ignores h d
def moment (f : Kernel) : Kernel := fun z => f z * Real.sqrt (f z)
def cube (f : Kernel) : Kernel := fun z => f z ^ 3

lemma cube_amgm {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : s ^ 3 ≤ a*b*c) : 3*s ≤ a+b+c := by
  have hd : 27*(a*b*c) ≤ (a+b+c)^3 := by
    have h1 := mul_nonneg (sq_nonneg (a-b)) hc
    have h2 := mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*a+4*b+c by positivity)
    nlinarith only [h1,h2]
  by_contra! ht
  have hlt := pow_lt_pow_left₀ ht (by positivity) (by decide : 3 ≠ 0)
  nlinarith only [hlt,h,hd]

lemma avg3_point {a b c x A B C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : x^3 ≤ a*b*c) :
    3*x ≤ (A * B * C)^(1/3:ℝ) * (a/A + b/B + c/C) := by
  let m := (A * B * C)^(1/3:ℝ)
  have hm : 0 < m := by unfold m; positivity
  have he : m^3 = A * B * C := by
    unfold m
    convert Real.rpow_inv_natCast_pow (x := A*B*C) (by positivity)
      (by decide : 3 ≠ 0) using 2
    norm_num
  have h : (x/m)^3 ≤ a/A*(b/B)*(c/C) := by
    rw [div_pow,he,div_mul_div_comm,div_mul_div_comm]
    exact div_le_div_of_nonneg_right hx (by positivity)
  have hs := cube_amgm (div_nonneg ha hA.le) (div_nonneg hb hB.le) (div_nonneg hc hC.le) h
  rw [← mul_div_assoc,div_le_iff₀ hm,mul_comm _ m] at hs
  exact hs

lemma mix3 {x y a b c d e f p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : x^3 ≤ a*b*c) (hy : y^3 ≤ d*e*f) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (q*x+p*y)^3 ≤ (q*a+p*d)*(q*b+p*e)*(q*c+p*f) := by
  by_cases hz : q*x+p*y = 0
  · rw [hz]
    norm_num
    positivity
  have hpos : 0 < a*b*c ∨ 0 < d*e*f := by
    rcases hx0.eq_or_lt with h0|h0
    · right
      have h1 : 0 < y := hy0.lt_of_ne fun h1 => hz (by rw [← h0,← h1]; ring)
      exact (pow_pos h1 _).trans_le hy
    · exact .inl ((pow_pos h0 _).trans_le hx)
  have pr {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 < r*s*t) :
      0 < r ∧ 0 < s ∧ 0 < t := by
    have h := pos_of_mul_pos_left hh ht
    exact ⟨pos_of_mul_pos_left h hs,pos_of_mul_pos_right h hr,
      pos_of_mul_pos_right hh (mul_nonneg hr hs)⟩
  have hABC : 0 < q*a+p*d ∧ 0 < q*b+p*e ∧ 0 < q*c+p*f := by
    rcases hpos with hh|hh
    · obtain ⟨h1,h2,h3⟩ := pr ha hb hc hh
      exact ⟨by positivity,by positivity,by positivity⟩
    · obtain ⟨h1,h2,h3⟩ := pr hd he hf hh
      exact ⟨by positivity,by positivity,by positivity⟩
  obtain ⟨hA,hB,hC⟩ := hABC
  have h1 := mul_le_mul_of_nonneg_left (avg3_point ha hb hc hA hB hC hx) hq.le
  have h2 := mul_le_mul_of_nonneg_left (avg3_point hd he hf hA hB hC hy) hp.le
  let m := ((q*a+p*d)*(q*b+p*e)*(q*c+p*f))^(1/3:ℝ)
  have h3 : q*x+p*y ≤ m := by
    have h4 : q * (a/(q*a+p*d)+b/(q*b+p*e)+c/(q*c+p*f)) +
        p * (d/(q*a+p*d)+e/(q*b+p*e)+f/(q*c+p*f)) = 3 := by
      field_simp
      ring
    unfold m
    linarith only [h1,h2,congrArg (fun z => ((q*a+p*d)*(q*b+p*e)*(q*c+p*f))^(1/3:ℝ)*z) h4]
  refine (pow_le_pow_left₀ (by positivity) h3 3).trans_eq ?_
  unfold m
  convert Real.rpow_inv_natCast_pow (x := (q*a+p*d)*(q*b+p*e)*(q*c+p*f)) (by positivity)
    (by decide : 3 ≠ 0) using 2
  norm_num

lemma mix_a {x y a b c e f p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : q+p=1)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : x^3 ≤ a^2*b*c) (hy : y^3 ≤ a^2*e*f) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (q*x+p*y)^3 ≤ (q*a+p*a)^2*(q*b+p*e)*(q*c+p*f) := by
  have h := mix3 hp hq (sq_nonneg a) hb hc (sq_nonneg a) he hf hx hy hx0 hy0
  rw [←add_mul q p (a^2),hpq,one_mul] at h
  rw [←add_mul q p a,hpq,one_mul]
  exact h

lemma mix_c {x y a b c d e p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : x^3 ≤ a^2*b*c) (hy : y^3 ≤ d^2*e*c) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hpq : q+p=1) :
    (q*x+p*y)^3 ≤ (q*a+p*d)^2*(q*b+p*e)*(q*c+p*c) := by
  rw [show q*c+p*c=c by rw [← add_mul,hpq,one_mul]]
  rw [show a^2*b*c=a*a*(b*c) by ring] at hx
  rw [show d^2*e*c=d*d*(e*c) by ring] at hy
  have h := mix3 hp hq ha ha (mul_nonneg hb hc) hd hd (mul_nonneg he hc) hx hy hx0 hy0
  convert h using 1
  ring

lemma ignore_moment {f : Kernel} (h : Ignores f d) (p : Bias) (b : Bool) :
    avg (pin p d b) (moment f) = avg p (moment f) := by
  apply pin_relabel
  intro x y he
  unfold moment
  rw [h x y he]

lemma ignore_cube {f : Kernel} (h : Ignores f d) (p : Bias) (b : Bool) :
    avg (pin p d b) (cube f) = avg p (cube f) := by
  apply pin_relabel
  intro x y he
  unfold cube
  rw [h x y he]

theorem mixed_holder_core {f g h : Kernel}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z)
    (hdep : ReadTwo f g h) (p : Bias) :
    (avg p (fun z => f z * g z * h z))^3 ≤
      (avg p (moment f))^2 * avg p (cube g) * avg p (cube h) := by
  by_cases h0 : live p = ∅
  · obtain ⟨z,hz⟩ := pure_law h0
    simp only [hz,moment,cube,mul_pow,Real.sq_sqrt (hf z)]
    exact le_of_eq (by ring)
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  have hx := mixed_holder_core hf hg hh hdep (pin p d false)
  have hy := mixed_holder_core hf hg hh hdep (pin p d true)
  have hp := (mem_live.mp hd).1
  have hq := sub_pos.mpr (mem_live.mp hd).2
  have hpq : 1-(p d:ℝ)+(p d:ℝ)=1 := by ring
  have ha (q : Bias) := avg_nonneg (g:=moment f)
    (fun z => mul_nonneg (hf z) (Real.sqrt_nonneg _)) q
  have hb (q : Bias) := avg_nonneg (g:=cube g) (fun z => pow_nonneg (hg z) _) q
  have hc (q : Bias) := avg_nonneg (g:=cube h) (fun z => pow_nonneg (hh z) _) q
  have hu (b : Bool) := avg_nonneg (g:=fun z => f z*g z*h z)
    (fun z => mul_nonneg (mul_nonneg (hf z) (hg z)) (hh z)) (pin p d b)
  rw [avg_split p d,avg_split p d (moment f),avg_split p d (cube g),avg_split p d (cube h)]
  rcases hdep d with ih|ih|ih
  · rw [ignore_moment ih] at hx hy
    rw [ignore_moment ih,ignore_moment ih]
    exact mix_a hp hq hpq (ha p) (hb _) (hc _) (hb _) (hc _) hx hy (hu false) (hu true)
  · rw [ignore_cube ih] at hx hy
    rw [ignore_cube ih,ignore_cube ih]
    rw [mul_right_comm _ (avg p (cube g))] at hx hy
    rw [mul_right_comm _ (_*avg p (cube g)+_*avg p (cube g))]
    exact mix_c hp hq (ha _) (hc _) (hb p) (ha _) (hc _) hx hy (hu false) (hu true) hpq
  · rw [ignore_cube ih] at hx hy
    rw [ignore_cube ih,ignore_cube ih]
    exact mix_c hp hq (ha _) (hb _) (hc p) (ha _) (hb _) hx hy (hu false) (hu true) hpq
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
