import ClashScalar

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel Opposition
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {w s x y a d B : ℝ}
    {e : Axis} {l : Player}

lemma triple (ht : Admissible t) (p : Bias) (b : Bool) {U : Team} (hc : U.card=3) :
    8*(avg p (raw t b U)*avg p (raw t (!b) U)) ≤ 31/50 := by
  obtain ⟨q,rfl⟩ := triangle_of_card hc
  have hh := q.first_cap ht p
  unfold block at hh
  rw [patch_avg,patch_avg] at hh
  cases b
  · rw [mul_comm (avg _ _)]; exact hh
  exact hh

lemma pay {A E N Z : ℝ} (hv : 0<value 7) (ha : 0≤a) (hd : d∈Set.Ioo (0:ℝ) 1)
    (hb : 0<B) (hj : value 7=Z*B) (ht : 8*(A*E)≤31/50)
    (hA : 0≤A) (hE : B≤E) (hm : value 7≤d*(a*A)+(1-d)*N) :
    value 7^2≤(31/400)*(a*d*Z)+(1-d)*N*value 7 := by
  have hz : 0<Z := pos_of_mul_pos_left (hv.trans_eq hj) hb.le
  have h1 := mul_le_mul_of_nonneg_left hE hA
  have h2 := mul_nonneg (mul_nonneg ha hd.1.le) hz.le
  linarith only [mul_le_mul_of_nonneg_right hm hv.le,
    congrArg (fun q => d*(a*A)*q) hj,
    mul_le_mul_of_nonneg_left h1 h2,mul_le_mul_of_nonneg_left ht h2]

lemma pin_cost (H : Live p t r b) (ht : Least p t (value 7) w)
    (ha : Arm r l e) (hd : e∈live p)
    (hh : Least p (decorate r t b) (value 7) d)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s) :
    value 7^2≤(31/400)*(frac r p b*side d b*J (prob (p r.d) b) (prob (p r.f) b) s) +
      (1-side d b)*winMass t (!b) (pin p e b)*value 7 := by
  let q := decorate r t b
  let U := r.teamᶜ.erase l
  have hc : U.card=3 := by
    unfold U
    rw [Finset.card_erase_of_mem ha.out,Finset.card_compl,r.team_card];rfl
  have h1 : winMass q b (pin p e b)≤frac r p b*avg p (raw q b U) := by
    refine le_trans ?_ (ha.plus (shaped _ ht.admissible _) p)
    have hi : Ignores (raw q b e.valᶜ) e :=
      (raw_sees _ _ _).omit (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp h1) h2)
    rw [←pin_relabel p e b _ hi]
    exact avg_mono _ (win_le_raw _ _ _)
  have h2 : winMass q (!b) (pin p e b)≤winMass t (!b) (pin p e b) := by
    apply avg_support_le
    intro z hz
    rcases le_or_gt (win q (!b) z) 0 with hu|hu
    · exact hu.trans (Finset.prod_nonneg fun _ _ => (face_range _ _).1)
    have hwin := no_extra ht hh.admissible (H.keep ht) (b:= !b) (z:=z) ⟨pin_unmass hd hz,hu⟩
    have heq : win t (!b) z=1 :=
      Finset.prod_eq_one fun i _ => hwin.person_one ht.admissible i
    rw [heq]
    exact Finset.prod_le_one (fun _ _ => (face_range _ _).1) (fun _ _ => (face_range _ _).2)
  have h3 : back t p b r.teamᶜ≤avg p (raw q (!b) U) := by
    apply avg_mono
    intro z
    rw [raw,←Finset.mul_prod_erase _ _ ha.out]
    refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => (face_range _ _).1))
      (face_range _ _).2) ?_
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i hi
    have hn := Finset.mem_compl.mp (Finset.mem_erase.mp hi).2
    have hu : i≠r.k := fun he => hn (by rw [he];simp [Triangle.team])
    simp [q,output,decorate,hn,hu]
  have hw : 0<1-side d b := by rw [←side_inv];exact side_pos hh.weight _
  have he := split_score hh hd b b
  apply pay (lt_trans (by norm_num [Vlo]) lower_numeric) (frac_range H).1.le
    ⟨side_pos hh.weight b,sub_pos.mp hw⟩ S.bpos S.back
    (triple hh.admissible p b hc) (avg_nonneg (raw_nn _ _ _) p) h3
  exact he.ge.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (side_pos hh.weight _).le)
    (mul_le_mul_of_nonneg_left h2 hw.le))

lemma large (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s)
    (E : Entries r t p b (prob (p r.d) b) (prob (p r.f) b) d) : 31/100<s := by
  rcases le_total (prob (p r.d) b) (prob (p r.f) b) with h|h
  · exact S.large E h
  obtain ⟨q,hq,_,_,_,h1,h2,_,h3⟩ := Opposition.flip H
  obtain ⟨w',ht',hq'⟩ := hq.replace ht
  have e := entries ht.admissible hq' ht'
  obtain ⟨s',S'⟩ := e.booking (hq'.strict ht')
  have hv := S'.large e (by rwa [h1,h2])
  have hh := S'.back
  rw [h1,h2,h3] at hh
  have he : s=s' := by
    have ht' := S.back
    unfold dark span off at ht' hh
    apply mul_left_cancel₀ (mul_pos (mul_pos (off_pos S.xpos S.ypos)
      (mul_pos S.xpos.1 S.ypos.1)) S.bpos).ne'
    unfold off
    linarith only [ht',hh]
  rwa [he]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Clash
