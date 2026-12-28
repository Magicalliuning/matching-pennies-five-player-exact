import Witness

/-! The two endpoints of an edge may keep using their former bit
when jointly selecting one of two replacement tables. Four slices
are reduced to two using the scalar supporting-weight lemma. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t u : Tab} {d : Axis}

lemma weighted_ceiling {ι : Type} [Fintype ι] (X Y : ι → ℝ) {v a b : ℝ}
    (hpair : ∀ i j, ∀ r : I, min (linear (X i) (X j) r) (linear (Y i) (Y j) r) ≤ v)
    (hs : ∀ w ∈ Set.Icc (0:ℝ) 1, ∀ c : ℝ,
      (∀ i, linear (X i) (Y i) w ≤ c) → linear a b w ≤ c) :
    min a b ≤ v := by
  by_contra! hh
  obtain ⟨c,hc,hm⟩ := exists_between hh
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hm
  let x := fun i => X i-c
  let y := fun i => Y i-c
  have he (r s t : ℝ) : linear (r-c) (s-c) t = linear r s t - c := by
    unfold linear;ring
  have hp (i j) (r : I) : min (linear (x i) (x j) r) (linear (y i) (y j) r) < 0 := by
    unfold x y
    rw [he,he,min_lt_iff,sub_neg,sub_neg,←min_lt_iff]
    exact lt_of_le_of_lt (hpair i j r) hc
  have hsmall (i) (_ : i ∈ (Finset.univ : Finset ι)) : min (x i) (y i) < 0 := by
    simpa only [linear,sub_add_cancel,←add_mul,add_sub_cancel,one_mul] using hp i i 1
  have hpos : ∃ i ∈ (Finset.univ : Finset ι), 0 < x i := by
    by_contra! hn
    have hu := hs 1 ⟨zero_le_one,le_rfl⟩ c (fun i => by
      simpa [linear,x] using sub_nonpos.mp (hn i (Finset.mem_univ _)))
    simp [linear,not_le.mpr ha] at hu
  obtain ⟨w,hw,hres⟩ := supporting_weight Finset.univ x y hsmall
    (fun i _ j _ r => (hp i j r).le) hpos
  have hu := hs w ⟨hw.1.le,hw.2.le⟩ c fun i => by
    have hh' := hres i (Finset.mem_univ _)
    unfold x y at hh'
    rw [he] at hh'
    exact sub_nonpos.mp hh'
  unfold linear at hu
  linarith only [hu,mul_lt_mul_of_pos_left ha hw.1,mul_lt_mul_of_pos_left hb (sub_pos.mpr hw.2)]

lemma pin_mixture (hu : Outside d t u) (p : Bias) (a b : Bool) (s : I) :
    min (linear (headPoly (pin p d a) u) (headPoly (pin p d b) t) s)
        (linear (tailPoly (pin p d a) u) (tailPoly (pin p d b) t) s) ≤ value 7 := by
  have hh := segment p d (!b) b (by cases b <;> decide) s (clamped_outside hu a)
    ((clamped_blind _ _ _).fixed _)
  have h1 := (clamped_agrees u d a).pin_scores p
  have h2 := (clamped_blind u d a).fixed p a
  rwa [←h2.1,←h2.2,h1.1,h1.2] at hh

lemma ceiling_linear {a b c : ℝ} {u : I} (ha : a ≤ c) (hb : b ≤ c) :
    linear a b u ≤ c := by
  unfold linear
  linarith only [mul_le_mul_of_nonneg_left ha u.property.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr u.property.2)]

lemma interchange_linear (a b c d x y : ℝ) :
    linear (linear a b x) (linear c d x) y = linear (linear a c y) (linear b d y) x := by
  unfold linear;ring

theorem pair_mix (hu : Outside d t u) (p : Bias) (s : I) :
    min (linear (headPoly p u) (headPoly p t) s)
        (linear (tailPoly p u) (tailPoly p t) s) ≤ value 7 := by
  let F (a : Bool) := if a then u else t
  let X (z : Bool × Bool) := headPoly (pin p d z.2) (F z.1)
  let Y (z : Bool × Bool) := tailPoly (pin p d z.2) (F z.1)
  apply weighted_ceiling X Y
  · intro i j r
    have h : Outside d (F j.1) (F i.1) := by
      intro l hl
      cases i.1 <;> cases j.1 <;> simp [F,hu l hl]
    exact pin_mixture h _ _ _ _
  intro w _ c hh
  have hcap (a : Bool) : linear (headPoly p (F a)) (tailPoly p (F a)) w ≤ c := by
    change linear (avg p (plus (F a))) (avg p (minus (F a))) w ≤ c
    rw [avg_split p d (plus (F a)),avg_split p d (minus (F a)),add_comm,add_comm ((1-(p d:ℝ))*_)]
    exact le_trans (interchange_linear (X (a,true)) (X (a,false)) (Y (a,true))
      (Y (a,false)) (p d) w).le (ceiling_linear (hh _) (hh _))
  rw [interchange_linear]
  exact ceiling_linear (hcap true) (hcap false)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
