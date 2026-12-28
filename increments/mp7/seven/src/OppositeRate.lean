import OppositeArm
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

lemma opposite_cost (ht : Least p t (value 7) w) (hd : d∈live p)
    (hf : Forces t p d (!b)) :
    side w b * avg p (raw t b d.valᶜ)=value 7 := by
  have hh := hf.cost hd ht
  rwa [Bool.not_not,side_inv,sub_sub_cancel] at hh

lemma frac_range (h : Live p t r b) : frac r p b ∈ Set.Ioo (0:ℝ) 1 := by
  have hd := prob_live h.ld b
  have hf := prob_live h.lf b
  exact ⟨mul_pos hd.1 hf.1,(mul_le_of_le_one_right hd.1.le hf.2.le).trans_lt hd.2⟩

lemma bridge_live (h : Live p t r b) : ¬Isolated p r.d := by
  intro hh
  have hd := hh.2 r.f h.lf r.distinct.2.2.symm
  exact Finset.disjoint_left.mp hd (show r.k∈r.d.val by rw [r.edges.1];simp)
    (by rw [r.edges.2.2];simp)

lemma Arm.four (ha : Arm r l d) (h : Live p t r b) (h0 : Shaped r t b)
    (ht : Least p t (value 7) w) (hd : d∈live p) (hf : Forces t p d (!b)) :
    (1-frac r p b)*(1-side w b)*back t p b (r.teamᶜ.erase l)<value 7 := by
  have he := side_pos ht.weight (!b)
  rw [side_inv] at he
  have hv := opposite_cost ht hd hf
  have h1 : value 7≤frac r p b*side w b*avg p (raw t b (r.d.val ∪ d.val)ᶜ) := by
    rw [ha.leaves]
    linarith only [hv,mul_le_mul_of_nonneg_left (ha.plus h0 p) (side_pos ht.weight b).le]
  have hh := refusal ht h.ld hd ha.disjoint (bridge_live h) (frac_range h)
    ⟨side_pos ht.weight b,by linarith only [he]⟩ h1
  rw [ha.leaves] at hh
  exact hh

theorem Arm.capacity (ha : Arm r l d) (h : Live p t r b) (h0 : Shaped r t b)
    (ht : Least p t (value 7) w) (hd : d∈live p) (hf : Forces t p d (!b)) :
    (1-frac r p b)*(1-side w b)*back t p b r.teamᶜ < prob (p d) (!b)*value 7 := by
  have he := side_pos ht.weight (!b)
  rw [side_inv] at he
  have hu := mul_le_mul_of_nonneg_left (ha.minus h0 h.ld h.lf hf)
    (mul_nonneg (sub_nonneg.mpr (frac_range h).2.le) he.le)
  linarith only [hu,mul_lt_mul_of_pos_left (ha.four h h0 ht hd hf) (prob_live hd (!b)).1]

lemma low_neg (h : Shaped r t b) (p : Bias) (c : Bool) :
    winMass t (!b) (pin p r.e c) ≤ (1-frac r p b)*back t p b r.teamᶜ := by
  let q := pin p r.e c
  let B := raw t (!b) r.teamᶜ
  have hb : Independent r B := Independent.outside _ _ _
  have hu : winMass t (!b) q ≤
      avg q (fun z => B z - arm r.d b (arm r.f b B) z) := by
    unfold winMass
    apply avg_mono
    intro z
    rw [win_eq r t,person_flip t r.k,h.center]
    have he : B z-arm r.d b (arm r.f b B) z=(1-lamp r.d b z*lamp r.f b z)*B z := by
      unfold arm;ring
    rw [he, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr
      (mul_le_one₀ (lamp_range _ _ _).2 (lamp_range _ _ _).1 (lamp_range _ _ _).2))
      (raw_nn _ _ _ _))
      (mul_le_one₀ (face_range _ _).2 (face_range _ _).1 (face_range _ _).2)
  rw [avg_sub,double _ _ _ hb] at hu
  unfold q at hu
  rw [pin_relabel _ _ _ _ (hb _ r.in_team.2.1)] at hu
  simp only [pin,Function.update_of_ne r.distinct.1,
    Function.update_of_ne r.distinct.2.1.symm] at hu
  rw [sub_mul,one_mul]
  exact hu

lemma split_score (ht : Least p t (value 7) w) (he : e∈live p) (b c : Bool) :
    side w b*winMass t b (pin p e c)+(1-side w b)*winMass t (!b) (pin p e c)=value 7 := by
  have hh := ht.axis e he c
  change linear (winMass t true (pin p e c)) (winMass t false (pin p e c)) w=_ at hh
  cases b
  · rw [add_comm]
    simpa only [side,linear,Bool.not_false,Bool.false_eq_true,↓reduceIte,sub_sub_cancel] using hh
  exact hh

theorem Arm.load (ha : Arm r l d) (h : Live p t r b) (h0 : Shaped r t b)
    (ht : Least p t (value 7) w) (hd : d∈live p) (hf : Forces t p d (!b)) :
    prob (p d) b * value 7 < side w b * winMass t b (pin p r.e (!b)) := by
  have he := side_pos ht.weight (!b)
  rw [side_inv] at he
  have hh := ha.capacity h h0 ht hd hf
  rw [inv_prob] at hh
  linarith only [hh,split_score ht h.flex.1 b (!b),
    mul_le_mul_of_nonneg_left (low_neg h0 p (!b)) he.le]


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
