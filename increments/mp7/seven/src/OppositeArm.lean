import DoublePair
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

structure Arm (r : Triangle) (l : Player) (d : Axis) : Prop where
  out : l∈r.teamᶜ
  ends : d.val={r.j,l}

structure Shaped (r : Triangle) (t : Tab) (b : Bool) : Prop where
  center : ∀ z, person t b r.k z=lamp r.d b z*lamp r.f b z
  low : ∀ z, z r.d=(!b) → z r.f=(!b) → person t b r.i z=0 ∧ person t b r.j z=0

lemma shaped (r : Triangle) (ht : Admissible t) (b : Bool) :
    Shaped r (decorate r t b) b := by
  refine ⟨fun z => (decor r ht b z).2.2,?_⟩
  intro z hd hf
  rw [(decor r ht b z).1,(decor r ht b z).2.1]
  cases b <;> simp [lamp,hd,hf]

def frac (r : Triangle) (p : Bias) (b : Bool) := prob (p r.d) b*prob (p r.f) b

lemma Arm.outer (h : Arm r l d) : d∉internal r.team := by
  have he : l∈d.val := by rw [h.ends];simp
  exact fun hh => (Finset.mem_compl.mp h.out) ((Finset.mem_filter.mp hh).2 he)

lemma Arm.disjoint (h : Arm r l d) : Disjoint r.d.val d.val := by
  have hl : l≠r.i ∧ l≠r.j ∧ l≠r.k := by simpa [Triangle.team] using h.out
  rw [r.edges.1,h.ends]
  simp [r.ij.symm,r.jk,hl.1,hl.2.2]

lemma Arm.leaves (h : Arm r l d) : (r.d.val ∪ d.val)ᶜ = r.teamᶜ.erase l := by
  rw [r.edges.1,h.ends]
  ext u
  simp only [Triangle.team,Finset.mem_insert,Finset.mem_compl,Finset.mem_union,Finset.mem_erase,
    Finset.mem_singleton]
  tauto

lemma Arm.outside (h : Arm r l d) :
    d.valᶜ=insert r.i (insert r.k (r.teamᶜ.erase l)) := by
  have hi : l≠r.i ∧ l≠r.j ∧ l≠r.k := by simpa [Triangle.team] using h.out
  ext u
  simp only [h.ends,Triangle.team,Finset.mem_compl,Finset.mem_insert,
    Finset.mem_erase,Finset.mem_singleton]
  by_cases h : u=r.i
  · subst u;simp [hi.1.symm,r.ij]
  by_cases h : u=r.k
  · subst u;simp [hi.2.2.symm,r.jk.symm]
  tauto

lemma Arm.plus (h : Arm r l d) (h0 : Shaped r t b) (p : Bias) :
    avg p (raw t b d.valᶜ) ≤ frac r p b * avg p (raw t b (r.teamᶜ.erase l)) := by
  have hr : Independent r (raw t b (r.teamᶜ.erase l)) := by
    intro e he
    apply (raw_sees _ _ _).omit
    exact Finset.disjoint_left.mpr fun _ h0 h1 =>
      (Finset.mem_compl.mp (Finset.mem_erase.mp h0).2) ((Finset.mem_filter.mp he).2 h1)
  rw [frac,←double _ _ _ hr]
  apply avg_mono
  intro z
  rw [h.outside,raw,Finset.prod_insert (by simp [Triangle.team,r.ki.symm]),
    Finset.prod_insert (by simp [Triangle.team])]
  change person t b r.i z * (person t b r.k z*raw t b (r.teamᶜ.erase l) z) ≤ _
  rw [h0.center,arm,arm,←mul_assoc (lamp _ _ _)]
  exact mul_le_of_le_one_left (mul_nonneg
    (mul_nonneg (lamp_range _ _ _).1 (lamp_range _ _ _).1) (raw_nn _ _ _ _)) (face_range _ _).2

lemma point_down (h0 : Shaped r t b) (hd : r.d∈live p) (hf : r.f∈live p)
    {z : Roll} (hz : 0<mass p z) (hw : 0<raw t (!b) r.teamᶜ z) :
    ∃ y, Wins t p (!b) y ∧ ∀ a∉internal r.team, y a=z a := by
  let y := Function.update (Function.update z r.d (!b)) r.f (!b)
  have hd0 : y r.d=(!b) := by simp [y,r.distinct.2.2.symm]
  have hf0 : y r.f=(!b) := by simp [y]
  have he : ∀ a∉internal r.team, y a=z a := by
    intro a ha
    simp [y,show a≠r.d from fun h => ha (h ▸ r.in_team.1),
      show a≠r.f from fun h => ha (h ▸ r.in_team.2.2)]
  refine ⟨y,⟨update_support hf (update_support hd hz _) _,?_⟩,he⟩
  have hr : raw t (!b) r.teamᶜ y=raw t (!b) r.teamᶜ z := by
    apply raw_sees
    intro i hi e hei
    exact he _ (fun h => (Finset.mem_compl.mp hi) ((Finset.mem_filter.mp h).2 hei))
  obtain ⟨h1,h2⟩ := h0.low y hd0 hf0
  rw [win_eq r t,person_flip,person_flip,person_flip,h1,h2,h0.center,hr]
  cases b <;> simpa [lamp,hd0,hf0] using hw

lemma Arm.minus (h : Arm r l d) (h0 : Shaped r t b) (hd : r.d∈live p) (hf : r.f∈live p)
    (ht : Forces t p d (!b)) :
    back t p b r.teamᶜ ≤ prob (p d) (!b)*back t p b (r.teamᶜ.erase l) := by
  have hi : Ignores (raw t (!b) (r.teamᶜ.erase l)) d := by
    apply (raw_sees _ _ _).omit
    apply Finset.disjoint_left.mpr
    intro i ha hb
    have hh := Finset.mem_erase.mp ha
    rw [h.ends,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with hb|hb
    · exact (Finset.mem_compl.mp hh.2) (by rw [hb];simp [Triangle.team])
    exact hh.1 hb
  unfold back
  rw [←single hi]
  apply avg_support_le
  intro z hz
  rcases (raw_nn t (!b) r.teamᶜ z).eq_or_lt with hh|hh
  · rw [←hh]
    exact mul_nonneg (lamp_range _ _ _).1 (raw_nn _ _ _ _)
  obtain ⟨y,hy,he⟩ := point_down h0 hd hf hz hh
  have hv := ht y hy
  rw [he _ h.outer] at hv
  rw [arm,lamp,if_pos hv,one_mul]
  unfold raw
  rw [←Finset.mul_prod_erase _ _ h.out]
  exact mul_le_of_le_one_left (raw_nn _ _ _ _) (face_range _ _).2


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
