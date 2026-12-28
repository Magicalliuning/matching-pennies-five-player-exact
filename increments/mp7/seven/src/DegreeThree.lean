import OppositeWitness
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

lemma port_ef (h : Live p t r b) : r.e∈ports p r.j ∧ r.f∈ports p r.j := by
  exact ⟨Finset.mem_filter.mpr ⟨h.flex.1,by rw [r.edges.2.1];simp⟩,
    Finset.mem_filter.mpr ⟨h.lf,by rw [r.edges.2.2];simp⟩⟩

lemma third (h : Live p t r b) (ht : Least p t (value 7) w)
    (hd : (ports p r.j).card≤3) :
    ∃ d, d≠r.e ∧ d≠r.f ∧ Free p t d ∧ ports p r.j={r.e,r.f,d} := by
  have hn : ¬SingleFree p t r.j r.e := fun hs =>
    (by have he := (single_many h ht hs).degree h;omega)
  obtain ⟨he,hf⟩ := port_ef h
  have hl : ¬∀ d∈ports p r.j, Free p t d → d=r.e := fun hh =>
    hn ⟨h.flex,(Finset.mem_filter.mp he).2,hh⟩
  push Not at hl
  obtain ⟨a,ha,hs,hu⟩ := hl
  have hv : a≠r.f := fun h0 => hs.2 b (h0 ▸ h.ff)
  have hh : ({r.e,r.f,a}:Batch)⊆ports p r.j := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> assumption
  refine ⟨a,hu,hv,hs,Eq.symm (Finset.eq_of_subset_of_card_le hh ?_)⟩
  simpa [hu.symm,hv.symm,r.distinct.2.1] using hd

lemma row_order (ht : Admissible t) {z y : Roll} (b : Bool) (i : Player)
    (h : ∀ a : Axis, i∈a.val → z a=b → y a=b) :
    person t b i z ≤ person t b i y := by
  cases b
  · apply sub_le_sub_left
    apply ht.1 i
    intro a
    change y a.val ≤ z a.val
    cases hz : z a.val
    · rw [h _ a.property hz]
    exact Bool.le_true _
  · apply ht.1 i
    intro a
    change z a.val ≤ y a.val
    cases hz : z a.val
    · exact Bool.false_le _
    rw [h _ a.property hz]

lemma high_response (h : Live p t r b) (ht : Least p t (value 7) w)
    (hd : (ports p r.j).card≤3) (z : Roll) (hz : 0<mass p z) :
    R r t b b z=1 := by
  obtain ⟨d,_,_,ha,hh⟩ := third h ht hd
  have hn := ha.2 b
  unfold Forces at hn
  push Not at hn
  obtain ⟨x,hx,h0⟩ := hn
  have hm : person t b r.j x ≤ R r t b b z := by
    unfold R Solo.leaf
    apply row_order ht.admissible
    intro a hi he
    by_cases hu : a∈internal r.team
    · simp [patch,hu,Solo.fix]
    rw [patch,if_neg hu]
    by_contra hf
    have hl := difference hx.1 hz (d:=a) (fun h => hf (h.symm.trans he))
    have hv : a∈ports p r.j := Finset.mem_filter.mpr ⟨hl,hi⟩
    rw [hh,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with hv|hv|hv
    · exact hu (hv ▸ r.in_team.2.1)
    · exact hu (hv ▸ r.in_team.2.2)
    exact h0 (hv ▸ he)
  rw [hx.person_one ht.admissible] at hm
  exact le_antisymm ((mode r ht.admissible b b).gy.range z).2 hm

lemma high_right (h : Live p t r b) (ht : Least p t (value 7) w)
    (hd : (ports p r.j).card≤3) : v r t p b b=back t p b r.teamᶜ := by
  unfold v crossPay Soft.pay back
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good p z).eq_or_lt with h0|h0
  · rw [←h0,zero_mul,zero_mul]
  dsimp only
  rw [high_response h ht hd _ h0,one_mul]

lemma high_left (h : Live p t r b) (ht : Least p t (value 7) w)
    (hd : (ports p r.i).card≤3) : u r t p b b=back t p b r.teamᶜ := by
  obtain ⟨q,hq,_,hj,_,_,_,he,hs⟩ := flip h
  have hh := high_right hq ht (by rwa [hj])
  unfold v R Solo.leaf Solo.fix at hh
  rw [hj,hs,he] at hh
  exact hh


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
