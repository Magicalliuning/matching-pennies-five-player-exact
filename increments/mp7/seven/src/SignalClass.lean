import Links
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

open Classical in
def freeSet (p : Bias) (t : Tab) : Batch := (live p).filter (Free p t)

open Classical in
def fixedSet (p : Bias) (t : Tab) (b : Bool) : Batch :=
  (live p).filter fun a => Forces t p a b ∧ (b=true ∨ ¬Forces t p a true)

def fringeSet (p : Bias) (t : Tab) (b : Bool) :=
  vertices (fixedSet p t b) \ vertices (freeSet p t)

variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {i : Player} {b : Bool} {x : Roll}

lemma free_mem : d ∈ freeSet p t ↔ Free p t d := by
  classical
  rw [freeSet,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

lemma fixed_mem : d ∈ fixedSet p t b ↔
    d ∈ live p ∧ Forces t p d b ∧ (b=true ∨ ¬Forces t p d true) := by
  classical
  rw [fixedSet,Finset.mem_filter]

lemma side_disjoint (p : Bias) (t : Tab) (b : Bool) :
    Disjoint (fixedSet p t b) (fixedSet p t (!b)) := by
  apply Finset.disjoint_left.mpr
  intro d h1 h2
  obtain ⟨_,h1,h1'⟩ := fixed_mem.mp h1
  obtain ⟨_,h2,h2'⟩ := fixed_mem.mp h2
  cases b
  · exact (h1'.resolve_left (by decide)) h2
  · exact (h2'.resolve_left (by decide)) h1

lemma free_disjoint (p : Bias) (t : Tab) (b : Bool) :
    Disjoint (freeSet p t) (fixedSet p t b) :=
  Finset.disjoint_left.mpr (fun _ h1 h2 => (free_mem.mp h1).2 b (fixed_mem.mp h2).2.1)

lemma signal_cases (hd : d ∈ live p) (t : Tab) (b : Bool) :
    d ∈ fixedSet p t b ∨ d ∈ fixedSet p t (!b) ∨ d ∈ freeSet p t := by
  by_cases ha : Forces t p d true
  · have he : d ∈ fixedSet p t true := fixed_mem.mpr ⟨hd,ha,.inl rfl⟩
    cases b
    · exact .inr (.inl he)
    · exact .inl he
  by_cases hb : Forces t p d false
  · have he : d ∈ fixedSet p t false := fixed_mem.mpr ⟨hd,hb,.inr ha⟩
    cases b
    · exact .inl he
    · exact .inr (.inl he)
  exact .inr (.inr (free_mem.mpr ⟨hd,by intro s; cases s; exact hb; exact ha⟩))

lemma signals (p : Bias) (t : Tab) (b : Bool) :
    live p=fixedSet p t b ∪ fixedSet p t (!b) ∪ freeSet p t := by
  ext d
  rw [Finset.mem_union,Finset.mem_union]
  constructor
  · intro h
    exact or_assoc.mpr (signal_cases h t b)
  · rintro ((h|h)|h)
    · exact (fixed_mem.mp h).1
    · exact (fixed_mem.mp h).1
    · exact (free_mem.mp h).1

lemma not_decode (ht : Least p t (value 7) w) (hd : d ∈ ports p i)
    (he : e ∈ ports p i) (hne : d≠e) (hf : Forces t p d b) :
    ¬Forces t p d (!b) := by
  obtain ⟨_,hi⟩ := Finset.mem_filter.mp hd
  obtain ⟨ha,hj⟩ := Finset.mem_filter.mp he
  exact not_both ht ha hne (fun h => Finset.disjoint_left.mp h hi hj) hf

lemma fixed_local (ht : Least p t (value 7) w) (hd : d ∈ ports p i)
    (he : e ∈ ports p i) (hne : d≠e) (hf : Forces t p d b) :
    d ∈ fixedSet p t b := by
  refine fixed_mem.mpr ⟨(Finset.mem_filter.mp hd).1,hf,?_⟩
  cases b
  · exact .inr (not_decode ht hd he hne hf)
  · exact .inl rfl

lemma fringe_ports (ht : Least p t (value 7) w) (hi : i ∈ fringeSet p t b) :
    ∀ d ∈ ports p i, d ∈ fixedSet p t b := by
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨e,he,hh⟩ := in_vertices.mp hx
  have h1 := fixed_mem.mp he
  have he' : e ∈ ports p i := Finset.mem_filter.mpr ⟨h1.1,hh⟩
  have hu : Plain p t i b ∨ Plain p t i (!b) := by
    have h0 := plain_of_no_incidence ht (i:=i)
      (fun a ha h' => hn (vertex_set (free_mem.mpr h') (Finset.mem_filter.mp ha).2))
    cases b
    · exact h0.symm
    · exact h0
  intro d hd
  by_cases hde : d=e
  · exact hde.symm ▸ he
  have hb := hu.resolve_right fun h0 => not_decode ht he' hd (Ne.symm hde) h1.2.1 (h0 e he')
  exact fixed_local ht hd he' hde (hb _ hd)

lemma fringe_disjoint (ht : Least p t (value 7) w) (b : Bool) :
    Disjoint (fringeSet p t b) (fringeSet p t (!b)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨d,hd,hj'⟩ := in_vertices.mp (Finset.mem_sdiff.mp hj).1
  exact Finset.disjoint_left.mp (side_disjoint p t b)
    (fringe_ports ht hi d (Finset.mem_filter.mpr ⟨(fixed_mem.mp hd).1,hj'⟩)) hd

lemma fringe_no_free (p : Bias) (t : Tab) (b : Bool) :
    Disjoint (fringeSet p t b) (vertices (freeSet p t)) :=
  Finset.disjoint_left.mpr fun _ hi hh => (Finset.mem_sdiff.mp hi).2 hh

lemma all_people (ht : Least p t (value 7) w) (b : Bool) :
    fringeSet p t b ∪ fringeSet p t (!b) ∪ vertices (freeSet p t) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  rw [Finset.mem_union,Finset.mem_union]
  by_cases hi : i ∈ vertices (freeSet p t)
  · exact .inr hi
  obtain ⟨a,ha,hh⟩ := ht.incident i
  rcases signal_cases ha t b with h|h|h
  · exact .inl (.inl (Finset.mem_sdiff.mpr ⟨vertex_set h hh,hi⟩))
  · exact .inl (.inr (Finset.mem_sdiff.mpr ⟨vertex_set h hh,hi⟩))
  · exact (hi (vertex_set h hh)).elim

lemma single_of_match (hm : Matched (freeSet p t)) (hi : i ∈ vertices (freeSet p t)) :
    ∃ d, SingleFree p t i d := by
  obtain ⟨d,hd,hi⟩ := in_vertices.mp hi
  exact ⟨d,free_mem.mp hd,hi,fun e he hf =>
    hm.inter (free_mem.mpr hf) hd (Finset.mem_filter.mp he).2 hi⟩

lemma m_covered (ht : Least p t (value 7) w) (hm : Matched (freeSet p t))
    (b : Bool) : vertices (freeSet p t) ⊆ vertices (fixedSet p t b) := by
  intro i hi
  obtain ⟨d,hf⟩ := single_of_match hm hi
  obtain ⟨a,ha,hb⟩ := hf.mixed ht b
  have hne : a≠d := fun he => hf.1.2 b (he ▸ hb)
  exact vertex_set (fixed_local ht ha (Finset.mem_filter.mpr ⟨hf.1.1,hf.2.1⟩) hne hb)
    (Finset.mem_filter.mp ha).2

lemma vertex_trigger (ht : Least p t (value 7) w) (hm : Matched (freeSet p t))
    (hx : Wins t p b x) (hi : i ∈ fringeSet p t (!b) ∪ vertices (freeSet p t)) :
    ∃ a ∈ fixedSet p t (!b) ∪ freeSet p t, i ∈ a.val ∧ x a=b := by
  rcases Finset.mem_union.mp hi with he|he
  · obtain ⟨y,hy⟩ := ht.winning (!b)
    obtain ⟨a,ha,h1,_⟩ := hit_colour ht i hx hy
    exact ⟨a,Finset.mem_union_left _ (fringe_ports ht he _ ha),(Finset.mem_filter.mp ha).2,h1⟩
  · obtain ⟨d,hf⟩ := single_of_match hm he
    rcases hf.trigger ht hx with hd|⟨a,ha,hb,hx'⟩
    · exact ⟨d,Finset.mem_union_right _ (free_mem.mpr hf.1),hf.2.1,hd⟩
    · have hne : a≠d := fun he => hf.1.2 _ (he ▸ hb)
      have hl := fixed_local ht ha (Finset.mem_filter.mpr ⟨hf.1.1,hf.2.1⟩) hne hb
      exact ⟨a,Finset.mem_union_left _ hl,(Finset.mem_filter.mp ha).2,hx'⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
