import LeafCover
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def gatePair (b : Bool) (x y : I) : I := if b then min x y else max x y

lemma gatePair_mono (b : Bool) {x y z u : I} (h1 : x≤y) (h2 : z≤u) :
    gatePair b x z ≤ gatePair b y u := by
  cases b
  · exact max_le_max h1 h2
  · exact min_le_min h1 h2

lemma gatePair_pure (b : Bool) {x y : I} (h1 : x=0 ∨ x=1) (h2 : y=0 ∨ y=1) :
    gatePair b x y=0 ∨ gatePair b x y=1 := by
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> cases b <;> simp [gatePair]

lemma gatePair_face (b : Bool) {x y : I} (h1 : x=0 ∨ x=1) (h2 : y=0 ∨ y=1) :
    face b (gatePair b x y)=face b x*face b y := by
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> cases b <;> simp [gatePair,face]

structure Form (r : Triangle) (b : Bool) (u : Tab) (g : Kernel) : Prop where
  arms : r.ArmsOnly g
  rows : ∀ (z : Roll), person u b r.i z=lamp r.d b z*lamp r.e b z ∧
    person u b r.j z=lamp r.e b z*lamp r.f b z ∧
    person u b r.k z=lamp r.d b z*(lamp r.f b z*g z)

variable {p : Bias} {t u : Tab} {a : Axis} {b : Bool} {g : Kernel} {r : Triangle} {w : ℝ}

def arrange (r : Triangle) (t : Tab) (p : Bias) (b : Bool) (L : Batch) : Tab :=
  fun i x => if i=r.i ∨ i=r.j then coded p b i x else if i=r.k then
    gatePair b (t i x) (requireAll (insert r.d (insert r.f L)) b i x) else t i x

lemma arrange_adm (r : Triangle) (ht : Admissible t) (p : Bias) (b : Bool) (L : Batch) :
    Admissible (arrange r t p b L) := by
  constructor
  · intro i x y he
    unfold arrange
    split
    · exact (coded_adm p b).1 i he
    split
    · exact gatePair_mono b (ht.1 i he) ((coded_adm (prior _) b).1 i he)
    · exact ht.1 i he
  · intro i x
    unfold arrange
    split
    · exact (coded_adm p b).2 i _
    split
    · exact gatePair_pure b (ht.2 i _) ((coded_adm (prior _) b).2 i _)
    · exact ht.2 i x

def gForm (r : Triangle) (t : Tab) (b : Bool) (L : Batch) :=
  fun z => r.middle t b z * stamp b L z

lemma arm_ext {L : Batch} (h : L ⊆ extAt r.team r.k) (t : Tab) (b : Bool) :
    r.ArmsOnly (gForm r t b L) := by
  intro x y he
  unfold gForm
  rw [r.middle_arms t b x y he,(stamp_read b L).weaken h x y he]

lemma center_lit {L : Batch} (hl : L ⊆ extAt r.team r.k)
    (b : Bool) (z : Roll) :
    person (requireAll (insert r.d (insert r.f L)) b) b r.k z =
      lamp r.d b z * (lamp r.f b z * stamp b L z) := by
  have hd : r.d ∉ L :=
    fun he => (Finset.mem_filter.mp (hl he)).2.2 r.in_team.1
  have hf : r.f ∉ L :=
    fun he => (Finset.mem_filter.mp (hl he)).2.2 r.in_team.2.2
  have h0 (a : Axis) (ha : a ∈ insert r.d (insert r.f L)) : r.k ∈ a.val := by
    rcases Finset.mem_insert.mp ha with h|h
    · rw [h,r.edges.1];simp
    rcases Finset.mem_insert.mp h with h|h
    · rw [h,r.edges.2.2];simp
    · exact (Finset.mem_filter.mp (hl h)).2.1
  rw [on_mask,Finset.filter_true_of_mem h0]
  unfold stamp
  rw [Finset.prod_insert (by simp [hd,r.distinct.2.2.symm]),Finset.prod_insert hf]

lemma Wing.form (hw : Wing p r a) (ht : Admissible t) (b : Bool)
    {L : Batch} (hl : L ⊆ extAt r.team r.k) :
    Form r b (arrange r t p b L) (gForm r t b L) := by
  refine ⟨arm_ext hl _ _,fun z => ?_⟩
  have h1 : person (arrange r t p b L) b r.i z = person (coded p b) b r.i z := by
    simp [person,output,arrange]
  have h2 : person (arrange r t p b L) b r.j z = person (coded p b) b r.j z := by
    simp [person,output,arrange]
  have h3 : person (arrange r t p b L) b r.k z =
      person t b r.k z * person (requireAll (insert r.d (insert r.f L)) b) b r.k z := by
    simp only [person,output,arrange,if_neg (show ¬(r.k=r.i ∨ r.k=r.j) from
      not_or.mpr ⟨r.ki,r.jk.symm⟩)]
    exact gatePair_face b (ht.2 _ _) ((coded_adm (prior _) b).2 _ _)
  rw [h1,h2,coded_read,coded_read,hw.left_ports,hw.right_ports,h3,center_lit hl]
  refine ⟨by simp [stamp,r.distinct.1],by simp [stamp,r.distinct.2.1],?_⟩
  unfold gForm
  by_cases hd : z r.d=b
  · by_cases hf : z r.f=b
    · rw [r.middle_equal _ hd hf];ring
    · simp [lamp,hf]
  · simp [lamp,hd]

lemma Wing.ext (hw : Wing p r a) : a ∈ extAt r.team r.k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw.center,?_⟩
  intro ha
  exact (r.as_two.2.2 a ha hw.center).elim hw.indep.2.2 hw.indep.1

lemma Form.shadow (hf : Form r b u g) (c : Bool) (z : Roll) :
    raw u (dye b c) r.team z=r.shadow b c g z := by
  have he (x : Bool) : raw u x r.team z=person u x r.i z*person u x r.j z*person u x r.k z := by
    unfold raw person
    rw [Triangle.team,Finset.prod_insert (by simp [r.ij,r.ki.symm]),
      Finset.prod_insert (by simp [r.jk]),Finset.prod_singleton,mul_assoc]
  have hu (a : Axis) : lamp a b z=flag (dye b (z a)) := by
    cases b <;> cases hx : z a <;> simp [lamp,dye,flag,hx]
  rw [he]
  obtain ⟨h0,h1,h2⟩ := hf.rows z
  cases c
  · rw [show dye b false=(!b) by cases b <;> rfl,person_flip,person_flip,person_flip,
      h0,h1,h2,hu,hu,hu];rfl
  · rw [show dye b true=b by cases b <;> rfl,h0,h1,h2,hu,hu,hu];rfl

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
