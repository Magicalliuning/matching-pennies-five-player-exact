import SoftScalar
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

namespace Triangle
variable (r : Triangle) {t : Tab} {p : Bias} {b : Bool} {g : Kernel}

def middle (t : Tab) (b : Bool) : Kernel := fun z =>
  person t b r.k (Function.update (Function.update z r.d b) r.f b)

def ArmsOnly (g : Kernel) := Uses (extAt r.team r.k) g
def TightTwo (t : Tab) (p : Bias) (b : Bool) :=
  (∀ z, Wins t p b z → r.allBits b z) ∧
  (∀ z, Wins t p (!b) z →
     (z r.d=(!b) ∨ z r.e=(!b)) ∧ (z r.e=(!b) ∨ z r.f=(!b)))

def shadow (b c : Bool) (g : Kernel) (z : Roll) :=
  Wire.Wing.wingGate c (dye b (z r.d)) (dye b (z r.e)) (dye b (z r.f)) (g z)

lemma middle_arms (t : Tab) (b : Bool) : r.ArmsOnly (r.middle t b) := by
  intro y z he
  unfold middle person output
  congr 2
  funext a
  by_cases hf : a.val=r.f
  · simp [hf]
  by_cases hd : a.val=r.d
  · simp [hd,r.distinct.2.2.symm]
  have hn : a.val ∉ internal r.team := by
    intro h
    exact (r.as_two.2.2 _ h a.property).elim hf hd
  have ha := he a.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property,hn⟩)
  simp only [Function.update_of_ne hf,Function.update_of_ne hd,ha]

lemma middle_equal (t : Tab) {z : Roll} (hd : z r.d=b) (hf : z r.f=b) :
    r.middle t b z=person t b r.k z := by
  have h1 : Function.update z r.d b=z := by rw [←hd,Function.update_eq_self]
  have h2 : Function.update z r.f b=z := by rw [←hf,Function.update_eq_self]
  rw [middle,h1,h2]

lemma shadow_nn (b c : Bool) {g : Kernel} (hg : ∀ z, g z ∈ Set.Icc (0:ℝ) 1) (z : Roll) :
    0 ≤ r.shadow b c g z := by
  have he (x y : Bool) :
      flag x*flag y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (flag_range _).1 (flag_range _).1,
      mul_le_one₀ (flag_range _).2 (flag_range _).1 (flag_range _).2⟩
  have hh (x y : Bool) : flag x*(flag y*g z) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (flag_range _).1 (mul_nonneg (flag_range _).1 (hg z).1),
      mul_le_one₀ (flag_range _).2 (mul_nonneg (flag_range _).1 (hg z).1)
        (mul_le_one₀ (flag_range _).2 (hg z).1 (hg z).2)⟩
  cases c
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (he _ _).2) (sub_nonneg.mpr (he _ _).2))
      (sub_nonneg.mpr (hh _ _).2)
  · exact mul_nonneg (mul_nonneg (he _ _).1 (he _ _).1) (hh _ _).1

lemma shadow_win (ht : Admissible t) (hs : r.TightTwo t p b) (c : Bool) {z : Roll}
    (hz : Wins t p (dye b c) z) : r.shadow b c (r.middle t b) z=1 := by
  cases c
  · rw [show dye b false=(!b) by cases b <;> rfl] at hz
    obtain ⟨h1,h2⟩ := hs.2 z hz
    have pair (x y : Bool) (h : x=(!b) ∨ y=(!b)) :
        flag (dye b x)*flag (dye b y)=0 := by
      rcases h with h|h <;> rw [h] <;> cases b <;> simp [dye,flag]
    have he : flag (dye b (z r.d))*(flag (dye b (z r.f))*r.middle t b z)=0 := by
      by_cases hd : z r.d=b
      · by_cases hf : z r.f=b
        · have hv := hz.person_one ht r.k
          rw [person_flip] at hv
          rw [r.middle_equal t hd hf,show person t b r.k z=0 by linarith,mul_zero,mul_zero]
        · have hu : dye b (z r.f)=false := by cases b <;> cases hx : z r.f <;> simp [dye,hx] at hf ⊢
          simp [hu,flag]
      · have hu : dye b (z r.d)=false := by cases b <;> cases hx : z r.d <;> simp [dye,hx] at hd ⊢
        simp [hu,flag]
    simp only [shadow,Wire.Wing.wingGate,Bool.false_eq_true,↓reduceIte,
      pair _ _ h1,pair _ _ h2,he,sub_zero,mul_one]
  · rw [show dye b true=b by cases b <;> rfl] at hz
    obtain ⟨h1,h2,h3⟩ := hs.1 z hz
    rw [shadow,r.middle_equal _ h1 h3,hz.person_one ht,h1,h2,h3]
    cases b <;> norm_num [Wire.Wing.wingGate,dye,flag]

lemma arm_shadow (hu : r.ArmsOnly g) (b c : Bool) (z y : Roll) :
    r.shadow b c g (patch (internal r.team) z y) =
      Wire.Wing.wingGate c (dye b (y r.d)) (dye b (y r.e)) (dye b (y r.f)) (g z) := by
  have he : g (patch (internal r.team) z y)=g z :=
    hu _ _ (fun a ha => by simp [patch,(Finset.mem_filter.mp ha).2.2])
  unfold shadow
  rw [he]
  simp only [patch,if_pos r.in_team.1,if_pos r.in_team.2.1,if_pos r.in_team.2.2]

lemma shadow_law (huse : r.ArmsOnly g) (p : Bias) (b c : Bool) (z : Roll) :
    avg p (fun y => r.shadow b c g (patch (internal r.team) z y)) =
    if c then prob (p r.d) b*prob (p r.f) b*prob (p r.e) b*g z else
      Soft.rebate (1-prob (p r.e) b*(prob (p r.d) b+prob (p r.f) b-prob (p r.d) b*prob (p r.f) b))
        (prob (p r.d) b*prob (p r.f) b*(1-prob (p r.e) b)) g z := by
  rw [funext (r.arm_shadow huse b c z)]
  rw [law3_apply p r.distinct.1 r.distinct.2.1 r.distinct.2.2 b
    (fun x y w => Wire.Wing.wingGate c x y w (g z))]
  cases c <;> simp [law3,bern,Wire.Wing.wingGate,flag,Soft.rebate] <;> ring

end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
