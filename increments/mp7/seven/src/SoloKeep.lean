import SoloCanon
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b c : Bool} {i : Player}
  {X Y : Kernel} {z : Roll}

lemma left_read (r : Triangle) (t : Tab) (hd : z r.d=b) (he : z r.e=c) :
    leaf r t b c r.i z=person t b r.i z := by
  unfold leaf person output
  congr 2
  funext a
  by_cases ha : a.val ∈ internal r.team
  · rw [patch,if_pos ha,fix]
    rcases r.as_two.1 a.val ha a.property with e|e
    · rw [e,if_neg r.distinct.1,hd]
    · rw [e,if_pos rfl,he]
  simp [patch,ha]

lemma right_read (r : Triangle) (t : Tab) (hf : z r.f=b) (he : z r.e=c) :
    leaf r t b c r.j z=person t b r.j z := by
  unfold leaf person output
  congr 2
  funext a
  by_cases ha : a.val ∈ internal r.team
  · rw [patch,if_pos ha,fix]
    rcases r.as_two.2.1 a.val ha a.property with e|e
    · rw [e,if_pos rfl,he]
    · rw [e,if_neg r.distinct.2.1.symm,hf]
  simp [patch,ha]

lemma OpenTip.cross (hr : OpenTip p r) (ht : Admissible t) :
    CrossPair t p r.d r.f := by
  apply cross_of_local ht (i:=r.k)
  intro a ha hi
  have hh := hr.step.sides ha hi
  rw [spoke_symm r.jk] at hh
  exact hh

lemma OpenTip.choose (hr : OpenTip p r) (ht : Least p t (value 7) w) :
    ∃ b, Forces t p r.d b ∧ Forces t p r.f b := by
  apply (hr.cross ht.admissible).common ht hr.ld hr.lf r.distinct.2.2.symm
  exact Finset.not_disjoint_iff.mpr ⟨r.k,by rw [r.edges.1];simp,by rw [r.edges.2.2];simp⟩

lemma keep (hr : OpenTip p r) (ht : Least p t (value 7) w)
    (hd : Forces t p r.d b) (hf : Forces t p r.f b)
    (he : ∀ z, 0 < mass p z → z r.e=c) :
    ∀ d z, Wins t p d z → win (clean r t b c) d z=1 := by
  intro d z hz
  apply Finset.prod_eq_one
  intro i _
  change person (clean r t b c) d i z=1
  by_cases hi : i ∈ r.team
  · obtain ⟨h1,h2,h3⟩ := (normal r ht.admissible b c).rows z
    simp only [Triangle.team,Finset.mem_insert,Finset.mem_singleton] at hi
    by_cases hb : d=b
    · subst d
      have hD := hd z hz
      have hF := hf z hz
      rw [left_read _ _ hD (he z hz.1),hz.person_one ht.admissible] at h1
      rw [right_read _ _ hF (he z hz.1),hz.person_one ht.admissible] at h2
      rcases hi with rfl|rfl|rfl <;> simp [h1,h2,h3,lamp,hD,hF]
    have hx : d=(!b) := by cases d <;> cases b <;> simp at hb ⊢
    subst d
    rw [person_flip]
    have hs (i : Player) : person t b i z=0 := by
      have hh := hz.person_one ht.admissible i
      rw [person_flip] at hh
      linarith
    rcases hi with rfl|rfl|rfl
    · rw [h1]
      by_cases ha : z r.d=b
      · rw [left_read _ _ ha (he z hz.1),hs,mul_zero,sub_zero]
      simp [lamp,ha]
    · rw [h2]
      by_cases ha : z r.f=b
      · rw [right_read _ _ ha (he z hz.1),hs,mul_zero,sub_zero]
      simp [lamp,ha]
    · rw [h3]
      rcases (hr.cross ht.admissible).singles ht hz with hh|hh
      · cases b <;> simp [lamp,hh]
      · cases b <;> simp [lamp,hh]
  have hn : i≠r.k := fun h => hi (by rw [h];simp [Triangle.team])
  have hh : person (clean r t b c) d i z=person t d i z := by
    simp [person,output,clean,hn,hi]
  exact hh.trans (hz.person_one ht.admissible i)

theorem OpenTip.renew (hr : OpenTip p r) (ht : Least p t (value 7) w) :
    ∃ u f g b v, Canon r b u f g ∧ Least p u (value 7) v ∧
      Forces u p r.d b ∧ Forces u p r.f b := by
  obtain ⟨b,hd,hf⟩ := hr.choose ht
  obtain ⟨x,hx⟩ := ht.winning b
  have he (z : Roll) (h0 : 0 < mass p z) : z r.e=x r.e := by
    by_contra hn
    exact hr.gap (difference h0 hx.1 hn)
  have hk := keep hr ht hd hf he
  have hu := clean_ok r ht.admissible b (x r.e)
  obtain ⟨v,hv⟩ := ht.retain hu hk
  exact ⟨_,_,_,b,v,normal r ht.admissible b (x r.e),hv,
    fun z h => hd z (no_extra ht hu hk h),fun z h => hf z (no_extra ht hu hk h)⟩

lemma OpenTip.weight (hr : OpenTip p r) (ht : Least p t (value 7) w)
    (hd : Forces t p r.d b) (hf : Forces t p r.f b) :
    prob (p r.d) b * prob (p r.f) b < side w b := by
  have hh : ports p r.k={r.d,r.f} := by
    ext e
    rw [ports,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hi⟩
      have he := hr.step.sides ha hi
      rw [spoke_symm r.jk] at he
      exact he
    · rintro (rfl|rfl)
      · exact ⟨hr.ld,by rw [r.edges.1];simp⟩
      · exact ⟨hr.lf,by rw [r.edges.2.2];simp⟩
  have hs : Plain p t r.k b := by
    intro a ha
    rw [hh,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have he := weight_strict ht hs (by rw [hh];simp [r.distinct.2.2.symm])
  rw [Wire.weight,hh,probSet,Finset.prod_insert (by simp [r.distinct.2.2.symm]),
    Finset.prod_singleton] at he
  exact he

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Solo
