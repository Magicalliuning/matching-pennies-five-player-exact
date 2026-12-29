import ClashStar
import ShiftBound

/-! Pair a tip with one neighbour on a fair bit. The other neighbour's
spoke is pinned to the forced colour. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {x y s : ℝ}

lemma uniform (ht : Admissible t) (p : Bias) (b : Bool) (d : Axis) :
    32*(avg p (raw t b d.valᶜ)*avg p (raw t (!b) d.valᶜ))≤57/80 := by
  let q : I := ⟨1/2,by norm_num,by norm_num⟩
  have he (c : Bool) := copy_pay t p d c q
  have hh := product_57 (copyAt_adm ht d) (Function.update p d q)
  change 128*(winMass (copyAt t d) true _*winMass (copyAt t d) false _)≤_ at hh
  rw [he,he] at hh
  norm_num [prob,q] at hh
  cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [hh]

lemma team (r : Triangle) : r.d.valᶜ=insert r.j r.teamᶜ := by
  ext i
  simp only [r.edges.1,Triangle.team,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
  by_cases h : i=r.j
  · subst i;simp [r.ij.symm,r.jk]
  tauto

lemma select (r : Triangle) (ht : Admissible t) (p : Bias) (b c : Bool) :
    avg (pin p r.f b) (fun z => person t b r.j z*raw t c r.teamᶜ z) =
      Soft.pay t p c r.teamᶜ (Extreme.mixed r t p b) := by
  have ho : Ignores (fun z => valueAt r t b r.j z*raw t c r.teamᶜ z) r.f := by
    intro z y he
    have hf := (Independent.outside t c r) _ r.in_team.2.2 z y he
    dsimp only [valueAt]
    rw [hf,he _ r.distinct.2.1]
    have hu := outer_ignore (mode r ht b (y r.e)).right
    rw [hu _ r.in_team.2.2 z y he]
  have h0 : avg (pin p r.f b) (fun z => person t b r.j z*raw t c r.teamᶜ z) =
      avg p (fun z => valueAt r t b r.j z*raw t c r.teamᶜ z) := by
    rw [←pin_relabel p r.f b _ ho]
    unfold avg
    apply Finset.sum_congr rfl
    intro z _
    rcases (mass_good (pin p r.f b) z).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    simp only [valueAt,right_read r t (support_pin_eq h) rfl]
  rw [h0,Extreme.mixed_pay,gauge_mean p r b]
  apply congrArg (Channel.gauge p r b)
  funext e
  apply select_mean (r:=r)
    ((outer_ignore (mode r ht b e).right).mul (Independent.outside _ _ r)) e
  intro z hz
  simp only [valueAt,hz]

lemma columns (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) :
    averageT r t p b ≤ avg (pin p r.f b) (raw t b r.d.valᶜ) ∧
    avg (pin p r.f b) (raw t (!b) r.d.valᶜ) =
      back t p b r.teamᶜ - Channel.gauge p r b (v r t p b) := by
  have eq (c : Bool) : raw t c r.d.valᶜ=
      fun z => person t c r.j z * raw t c r.teamᶜ z := by
    funext z
    rw [team,raw,Finset.prod_insert (by simp [Triangle.team])]
    rfl
  rw [eq,eq,select r ht]
  refine ⟨Extreme.mixed_bright r ht p b,?_⟩
  simp only [person_flip,sub_mul,one_mul]
  rw [avg_sub,pin_relabel p r.f b _ (Independent.outside t (!b) r _ r.in_team.2.2),
    select r ht,Extreme.mixed_pay]
  rfl

theorem trade (ht : Admissible t) (S : Booking r t p b x y s) :
    128*value 7^2*(1-x*s)≤57/20*(x*y)*J x y s := by
  obtain ⟨h1,h2⟩ := columns r ht p b
  have he := uniform ht (pin p r.f b) b r.d
  rw [h2,S.dull,show back t p b r.teamᶜ-x*s*back t p b r.teamᶜ=
    (1-x*s)*back t p b r.teamᶜ by ring] at he
  have h3 := sub_nonneg.mpr ((mul_le_of_le_one_right S.xpos.1.le S.range.2).trans S.xpos.2.le)
  have h4 : 32*(averageT r t p b*((1-x*s)*back t p b r.teamᶜ))≤57/80 := by
    linarith only [he,mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 S.bpos.le)]
  have hv : 0<value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  have hj : 0<J x y s := pos_of_mul_pos_left (hv.trans_eq S.back) S.bpos.le
  have hw : value 7^2=x*y*averageT r t p b*(J x y s*back t p b r.teamᶜ) := by
    rw [←S.front,show J x y s*back t p b r.teamᶜ=value 7 from S.back.symm,sq]
  rw [hw]
  linarith only [mul_le_mul_of_nonneg_right h4 (mul_pos (mul_pos S.xpos.1 S.ypos.1) hj).le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.TipPair
