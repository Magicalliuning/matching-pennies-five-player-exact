import ArmLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {b : Bool} {r : Arms} {w : ℝ}

lemma Wins.person_one {z : Roll} (hz : Wins t p b z) (ht : Admissible t) (i : Player) :
    person t b i z = 1 := by
  unfold person
  rw [win_support ht hz.2]
  cases b <;> simp [face]

lemma opposite_seen {d e : Axis} (h : Least p t (value 7) w)
    (hd : Forces t p d b) (he : e ∈ live p) (hne : d ≠ e)
    (hi : ¬ Disjoint d.val e.val) :
    ∃ z, Wins t p (!b) z ∧ z d=b := by
  by_contra! hn
  have hd' : Forces t p d (!b) := by
    intro z hz
    have hh := hn z hz
    cases hb : b <;> cases he : z d <;> simp_all only [Bool.not_false,Bool.not_true,
      ne_eq]
  have hu : Decodes t p d := by
    intro a
    cases b <;> cases a
    · exact hd
    · exact hd'
    · exact hd'
    · exact hd
  exact hi ((hu.isolated h).2 e he hne)

namespace Arms
variable (s : Arms)
lemma joint_pos (ht : Admissible t) {x y : Roll} (hx : Wins t p (!b) x)
    (hy : Wins t p (!b) y) (hd : x s.d=b) (hf : y s.f=b) :
    0 < s.meanCol t p (!b) b b := by
  let z : Roll := fun a => if x a=(!b) then x a else y a
  have hz : 0 < mass p z := by
    apply support.mpr
    intro a
    unfold z
    split
    · exact support.mp hx.1 a
    · exact support.mp hy.1 a
  have ht1 : Towards (!b) x (Function.update z s.d b) := by
    intro a ha
    by_cases h : a=s.d
    · simpa [h] using hd.symm.trans ((congrArg x h.symm).trans ha)
    · simp [h,z,ha]
  have ht2 : Towards (!b) y (Function.update z s.f b) := by
    intro a ha
    by_cases h : a=s.f
    · simpa [h] using hf.symm.trans ((congrArg y h.symm).trans ha)
    · by_cases h' : x a=(!b) <;> simp [h,z,ha,h']
  apply avg_atom (fun _ => raw_nn _ _ _ _) hz
  apply Finset.prod_pos
  intro i _
  rw [s.change_row]
  by_cases hi : i ∈ s.d.val
  · have hn := Finset.disjoint_left.mp s.df hi
    have he : output t i (s.edit b b z)=output t i (Function.update z s.d b) := by
      unfold output
      congr 1
      funext a
      have hv : a.val ≠ s.f := fun h => hn (h ▸ a.property)
      by_cases hh : a.val=s.d
      · simp [edit,hh]
      · simp [edit,hv,hh]
    rw [he]
    exact lt_of_lt_of_le (show 0 < person t (!b) i x by rw [hx.person_one ht];norm_num)
      (ht1.on_row ht i)
  · have he : output t i (s.edit b b z)=output t i (Function.update z s.f b) := by
      unfold output
      congr 1
      funext a
      have hv : a.val ≠ s.d := fun h => hi (h ▸ a.property)
      simp only [edit,if_neg hv]
      by_cases hh : a.val=s.f <;> simp [hh]
    rw [he]
    exact lt_of_lt_of_le (show 0 < person t (!b) i y by rw [hy.person_one ht];norm_num)
      (ht2.on_row ht i)

lemma factor (p : Bias) (b : Bool) (m : Bool → Bool → Bool → Kernel)
    (hm : ∀ x y u, Ignores (m x y u) s.d ∧ Ignores (m x y u) s.e ∧ Ignores (m x y u) s.f) :
    avg p (fun z => m (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) z) =
      law3 (prob (p s.d) b) (prob (p s.e) b) (prob (p s.f) b)
        (fun x y u => avg p (m x y u)) := by
  rw [bern_pull p s.d b (fun x z => m x (dye b (z s.e)) (dye b (z s.f)) z) (by
    intro a z v hv
    dsimp only
    rw [hv _ s.de.symm,hv _ s.ne.symm]
    exact (hm _ _ _).1 z v hv)]
  unfold law3
  congr 1
  funext x
  rw [bern_pull p s.e b (fun y z => m x y (dye b (z s.f)) z) (by
    intro a z v hv
    dsimp only
    rw [hv _ s.ef.symm]
    exact (hm _ _ _).2.1 z v hv)]
  congr 1
  funext y
  exact bern_pull p s.f b (m x y) (fun u => (hm _ _ _).2.2)

lemma mask (t : Tab) (p : Bias) (b c : Bool) (m : Bool → Bool → Bool → ℝ) :
    avg p (fun z => m (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) *
      raw t c s.e.valᶜ z) =
    law3 (prob (p s.d) b) (prob (p s.e) b) (prob (p s.f) b)
      (fun x y u => m x y u * s.meanCol t p c (dye b x) (dye b u)) := by
  let M := fun x y u z => m x y u * s.col t c (dye b x) (dye b u) z
  have he (z : Roll) : M (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) z =
      m (dye b (z s.d)) (dye b (z s.e)) (dye b (z s.f)) * raw t c s.e.valᶜ z := by
    simp only [M,dye_invol,s.col_self]
  have hi {f : Kernel} {a : Axis} (h : Ignores f a) (q : ℝ) :
      Ignores (fun z => q*f z) a := by intro z v hv;dsimp only;rw [h z v hv]
  have hu (x y u) : Ignores (M x y u) s.d ∧ Ignores (M x y u) s.e ∧ Ignores (M x y u) s.f := by
    obtain ⟨h1,h2,h3⟩ := s.col_ignore t c (dye b x) (dye b u)
    exact ⟨hi h1 _,hi h2 _,hi h3 _⟩
  rw [←funext he,s.factor p b M hu]
  simp only [M,avg_left,meanCol]

end Arms
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
