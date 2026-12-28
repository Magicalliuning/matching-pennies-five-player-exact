import LeafWing

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {t : Tab} {p : Bias} {b : Bool} {r : Triangle}

namespace Triangle
lemma shadow_le (ht : Admissible t) (hs : r.TightTwo t p b) (c : Bool) :
    winMass t (dye b c) p ≤
    avg p (fun z =>
      (if c then prob (p r.d) b*prob (p r.f) b*prob (p r.e) b*r.middle t b z else
        Soft.rebate
          (1-prob (p r.e) b*(prob (p r.d) b+prob (p r.f) b-prob (p r.d) b*prob (p r.f) b))
          (prob (p r.d) b*prob (p r.f) b*(1-prob (p r.e) b)) (r.middle t b) z) *
      raw t (dye b c) r.teamᶜ z) := by
  let G := r.shadow b c (r.middle t b)
  let H := raw t (dye b c) r.teamᶜ
  have h0 : winMass t (dye b c) p ≤ avg p (fun z => G z * H z) := by
    apply avg_support_le
    intro z hz
    rcases le_or_gt (win t (dye b c) z) 0 with he|he
    · exact he.trans (mul_nonneg (r.shadow_nn b c (g:=r.middle t b)
        (fun _ => face_range _ _) z) (raw_nn _ _ _ _))
    have h1 : G z=1 := r.shadow_win ht hs c ⟨hz,he⟩
    rw [h1,one_mul]
    exact win_le_raw _ _ _ _
  apply h0.trans_eq
  rw [←patch_avg (internal r.team) p (fun z => G z * H z)]
  apply congrArg (avg p)
  funext z
  have hd : Disjoint r.team r.teamᶜ :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp hj) hi)
  have hh (y : Roll) : H (patch (internal r.team) z y)=H z :=
    (raw_sees _ _ _).on_patch hd z y
  simp only [hh,avg_right]
  unfold G
  rw [r.shadow_law (r.middle_arms t b)]

theorem TightTwo.bound (hs : r.TightTwo t p b) (ht : Admissible t)
    (h : prob (p r.d) b * prob (p r.f) b ≤ 4/9)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 x (pairBias x) := by
  have hg : Uses (star r.k) (r.middle t b) := (r.middle_arms t b).weaken (by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩)
  have h1 := shadow_le ht hs true
  have h2 := shadow_le ht hs false
  have hd : dye b true=b := by cases b <;> rfl
  have hf : dye b false=(!b) := by cases b <;> rfl
  simp only [hd,↓reduceIte] at h1
  simp only [hf,Bool.false_eq_true,↓reduceIte] at h2
  apply Soft.soft_triangle (r:=r) (b:=b) ht (prob_range _ _) (prob_range _ _)
    (prob_range (p r.e) b) h hg (fun _ => face_range _ _) _ h2 hx he
  unfold Soft.pay
  rw [←avg_left]
  simpa only [mul_assoc] using h1

theorem wing_if (ht : Admissible t) (h : prob (p r.d) b * prob (p r.f) b ≤ 4/9)
    (hi : ∀ z, 0 < mass p z → person t b r.i z = lamp r.d b z*lamp r.e b z)
    (hj : ∀ z, 0 < mass p z → person t b r.j z = lamp r.e b z*lamp r.f b z)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    min (headPoly p t) (tailPoly p t) ≤ headScore 2 x (pairBias x) := by
  have hh : r.TightTwo t p b := by
    constructor
    · intro z hz
      have h1 := hz.person_one ht r.i
      have h2 := hz.person_one ht r.j
      rw [hi _ hz.1] at h1
      rw [hj _ hz.1] at h2
      have hu (a e : Axis) (h0 : lamp a b z*lamp e b z=1) : z a=b ∧ z e=b := by
        by_cases h1 : z a=b <;> by_cases h2 : z e=b <;> simp [lamp,h1,h2] at h0 ⊢
      exact ⟨(hu _ _ h1).1,hu _ _ h2⟩
    · intro z hz
      have h1 := hz.person_one ht r.i
      have h2 := hz.person_one ht r.j
      rw [person_flip,hi _ hz.1] at h1
      rw [person_flip,hj _ hz.1] at h2
      have hu (a e : Axis) (h0 : 1-lamp a b z*lamp e b z=1) :
          z a=(!b) ∨ z e=(!b) := by
        cases b <;> cases hh : z a <;> cases hh' : z e <;> simp [lamp,hh,hh'] at h0 ⊢
      exact ⟨hu _ _ h1,hu _ _ h2⟩
  exact hh.bound ht h hx he

end Triangle
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
