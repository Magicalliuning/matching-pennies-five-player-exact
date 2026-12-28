import ExtremeLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p : Bias} {t : Tab} {r : Triangle} {b : Bool} {i : Player} {s w x y : ℝ}

lemma omit_two (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool)
    (hi : i∈r.teamᶜ) :
    (1-prob (p r.d) b)*back t p b (r.teamᶜ.erase i) ≤
      avg p (raw (decorate r t b) (!b) (spoke r.j i).valᶜ) := by
  have hu : i≠r.i ∧ i≠r.j ∧ i≠r.k := by simpa [Triangle.team] using hi
  have eq : (spoke r.j i).valᶜ=insert r.i (insert r.k (r.teamᶜ.erase i)) := by
    ext a
    simp only [spoke,dif_pos hu.2.1.symm,Triangle.team,Finset.mem_compl,Finset.mem_insert,
      Finset.mem_erase,Finset.mem_singleton]
    by_cases h : a=r.i
    · subst a;simp [hu.1.symm,r.ij]
    by_cases h : a=r.k
    · subst a;simp [hu.2.2.symm,r.jk.symm]
    tauto
  let B := raw t (!b) (r.teamᶜ.erase i)
  have hb : Ignores B r.d := by
    apply (raw_sees t (!b) (r.teamᶜ.erase i)).omit
    exact Finset.disjoint_left.mpr fun _ h0 h1 =>
      (Finset.mem_compl.mp (Finset.mem_erase.mp h0).2) ((Finset.mem_filter.mp r.in_team.1).2 h1)
  have h0 : raw (decorate r t b) (!b) (r.teamᶜ.erase i)= B := by
    funext z
    apply Finset.prod_congr rfl
    intro j hj
    have hn := Finset.mem_compl.mp (Finset.mem_erase.mp hj).2
    have hk : j≠r.k := fun e => hn (by rw [e];simp [Triangle.team])
    simp [output,decorate,hk,hn]
  have hh : (1-prob (p r.d) b)*back t p b (r.teamᶜ.erase i)=
      avg p (fun z => B z-arm r.d b B z) := by
    rw [avg_sub,Solo.single hb]
    change (1-prob (p r.d) b)*avg p B=_
    ring
  rw [hh]
  apply avg_mono
  intro z
  by_cases h : z r.d=b
  · simp only [arm,lamp,h,if_true,one_mul,sub_self]
    exact raw_nn _ _ _ _
  rw [eq,raw,Finset.prod_insert (by simp [Triangle.team,r.ki.symm]),
    Finset.prod_insert (by simp [Triangle.team])]
  change B z-arm r.d b B z ≤ person (decorate r t b) (!b) r.i z *
    (person (decorate r t b) (!b) r.k z*raw (decorate r t b) (!b) (r.teamᶜ.erase i) z)
  rw [person_flip,person_flip,(decor r ht b z).1,(decor r ht b z).2.2,h0]
  simp [arm,lamp,h]

lemma cap (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s)
    (hi : i∈r.teamᶜ) :
    (1-prob (p r.d) b)*back t p b (r.teamᶜ.erase i) ≤
      (1-prob (p r.d) b*prob (p r.f) b*s)*back t p b r.teamᶜ := by
  obtain ⟨w',ht',h'⟩ := H.replace ht
  have e := entries ht.admissible h' ht'
  have h1 := ht'.side_bound (spoke r.j i) (!b)
  rw [side_inv] at h1
  have h2 := e.first
  rw [S.midX] at h2
  have hp : 0<1-side w' b := sub_pos.mpr e.dv.2
  apply le_of_mul_le_mul_left _ hp
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (omit_two r ht.admissible p b hi) hp.le]

lemma limited (H : Live p t r b) (ht : Least p t (value 7) w)
    (S : Booking r t p b (prob (p r.d) b) (prob (p r.f) b) s)
    (h : 97/100 ≤ prob (p r.f) b*s) :
    Petal.Limited p t r.teamᶜ (!b) (delta (prob (p r.d) b)) := by
  intro j hj
  have hd : 0<1-prob (p r.d) b := sub_pos.mpr S.xpos.2
  have he : (1-prob (p r.d) b)*delta (prob (p r.d) b)=3*prob (p r.d) b/100 := by
    unfold delta;field_simp
  apply le_of_mul_le_mul_left _ hd
  change (1-prob (p r.d) b)*back t p b (r.teamᶜ.erase j)≤
    (1-prob (p r.d) b)*((1+delta (prob (p r.d) b))*back t p b r.teamᶜ)
  linarith only [cap H ht S hj,congrArg (fun d => d*back t p b r.teamᶜ) he,
    mul_le_mul_of_nonneg_left h (mul_pos S.xpos.1 S.bpos).le]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Extreme
