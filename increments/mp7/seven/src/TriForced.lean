import CoreCases
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo
noncomputable section

variable {p : Bias} {t : Tab} {r : Triangle} {w : ℝ} {b c : Bool} {i : Player}
  {X Y : Kernel}

structure Frame (r : Triangle) (b : Bool) (t : Tab) (X Y : Kernel) : Prop where
  left : Uses (extAt r.team r.i) X
  right : Uses (extAt r.team r.j) Y
  gx : gentle b X
  gy : gentle b Y
  rows : ∀ z, person t b r.i z=lamp r.d b z*lamp r.e b z*X z ∧
    person t b r.j z=lamp r.e b z*lamp r.f b z*Y z ∧
    person t b r.k z=lamp r.d b z*lamp r.f b z

structure Full (r : Triangle) (b : Bool) (p : Bias) (t : Tab) : Prop where
  tip : Tip p r.k r.i r.j
  ld : r.d ∈ live p
  le : r.e ∈ live p
  lf : r.f ∈ live p
  fd : Forces t p r.d b
  fe : Forces t p r.e b
  ff : Forces t p r.f b

def fit (r : Triangle) (t : Tab) (b : Bool) : Tab :=
  fun i x => if i=r.k then Pool.triangleTest r b i x else
    if i∈r.team then gatePair b (Pool.triangleTest r b i x) (plug r t b b i x) else t i x

lemma fit_ok (r : Triangle) (ht : Admissible t) (b : Bool) :
    Admissible (fit r t b) := by
  have hp := plug_ok r ht b b
  have hr : Admissible (Pool.triangleTest r b) := coded_adm _ _
  constructor
  · intro i x y he
    unfold fit
    split
    · exact hr.1 i he
    split
    · exact gatePair_mono b (hr.1 i he) (hp.1 i he)
    · exact ht.1 i he
  · intro i x
    unfold fit
    split
    · exact hr.2 i x
    split
    · exact gatePair_pure b (hr.2 i x) (hp.2 i x)
    · exact ht.2 i x

lemma framing (r : Triangle) (ht : Admissible t) (b : Bool) :
    Frame r b (fit r t b) (Solo.leaf r t b b r.i) (Solo.leaf r t b b r.j) := by
  have hh := normal r ht b b
  refine ⟨hh.left,hh.right,hh.gx,hh.gy,?_⟩
  intro z
  obtain ⟨hi,hj,hk⟩ := Pool.triangle_row r b z
  have hr : Admissible (Pool.triangleTest r b) := coded_adm _ _
  have hl (i : Player) (h1 : i≠r.k) (h2 : i∈r.team) :
      person (fit r t b) b i z = person (Pool.triangleTest r b) b i z * Solo.leaf r t b b i z := by
    simp only [person,output,fit,if_neg h1,if_pos h2]
    exact gatePair_face b (hr.2 _ _) ((plug_ok r ht b b).2 _ _)
  rw [hl r.i r.ki.symm (by simp [Triangle.team]),hl r.j r.jk (by simp [Triangle.team]),hi,hj]
  exact ⟨rfl,rfl,by simpa only [person,output,fit,↓reduceIte] using hk⟩

lemma Full.kept (h : Full r b p t) (ht : Least p t (value 7) w) :
    ∀ d z, Wins t p d z → win (fit r t b) d z=1 := by
  intro d z hz
  have hc : CrossPair t p r.d r.f := by
    apply cross_of_local ht.admissible (i:=r.k)
    intro a ha hi
    have he := h.tip.sides ha hi
    rw [spoke_symm r.jk] at he
    exact he
  apply Finset.prod_eq_one
  intro i _
  change person (fit r t b) d i z=1
  by_cases hi : i ∈ r.team
  · obtain ⟨h1,h2,h3⟩ := (framing r ht.admissible b).rows z
    simp only [Triangle.team,Finset.mem_insert,Finset.mem_singleton] at hi
    by_cases hb : d=b
    · subst d
      have hD := h.fd z hz
      have hE := h.fe z hz
      have hF := h.ff z hz
      rw [left_read _ _ hD hE,hz.person_one ht.admissible] at h1
      rw [right_read _ _ hF hE,hz.person_one ht.admissible] at h2
      rcases hi with rfl|rfl|rfl <;> simp [h1,h2,h3,lamp,hD,hE,hF]
    have hx : d=(!b) := by cases d <;> cases b <;> simp at hb ⊢
    subst d
    rw [person_flip]
    have hs (j : Player) : person t b j z=0 := by
      have hh := hz.person_one ht.admissible j
      rw [person_flip] at hh
      linarith
    rcases hi with rfl|rfl|rfl
    · rw [h1]
      by_cases ha : z r.d=b
      · by_cases he : z r.e=b
        · rw [left_read _ _ ha he,hs,mul_zero,sub_zero]
        simp [lamp,he]
      simp [lamp,ha]
    · rw [h2]
      by_cases ha : z r.f=b
      · by_cases he : z r.e=b
        · rw [right_read _ _ ha he,hs,mul_zero,sub_zero]
        simp [lamp,he]
      simp [lamp,ha]
    · rw [h3]
      rcases hc.singles ht hz with hh|hh
      · cases b <;> simp [lamp,hh]
      · cases b <;> simp [lamp,hh]
  have hn : i≠r.k := fun h0 => hi (by rw [h0];simp [Triangle.team])
  have hh : person (fit r t b) d i z=person t d i z := by
    simp [person,output,fit,hn,hi]
  exact hh.trans (hz.person_one ht.admissible i)

theorem Full.renew (h : Full r b p t) (ht : Least p t (value 7) w) :
    ∃ u X Y v, Frame r b u X Y ∧ Least p u (value 7) v ∧ Full r b p u := by
  have hk := h.kept ht
  have hu := fit_ok r ht.admissible b
  obtain ⟨v,hv⟩ := ht.retain hu hk
  exact ⟨_,_,_,v,framing r ht.admissible b,hv,h.tip,h.ld,h.le,h.lf,
    fun z h0 => h.fd z (no_extra ht hu hk h0),
    fun z h0 => h.fe z (no_extra ht hu hk h0),
    fun z h0 => h.ff z (no_extra ht hu hk h0)⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Porch
