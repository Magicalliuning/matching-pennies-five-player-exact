import OppositeEscape
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Solo Channel
noncomputable section
variable {p q : Bias} {r : Triangle} {t t' : Tab} {i l : Player} {S : Team}
  {d e f : Axis} {b c : Bool} {x y w : ℝ}

def Clashes (p : Bias) (t : Tab) (r : Triangle) (b : Bool) (d : Axis) :=
  d∈live p ∧ Forces t p d (!b) ∧ ∃ l, Arm r l d

def Many (p : Bias) (t : Tab) (r : Triangle) (b : Bool) :=
  ∃ d e, Clashes p t r b d ∧ Clashes p t r b e ∧ d≠e

def Need (p : Bias) (t : Tab) (r : Triangle) (b : Bool) :=
  ∀ z, Wins t p b z → z r.e=(!b) → ∃ d, Clashes p t r b d ∧ z d=b

lemma clash_of (h : Live p t r b) (ht : Least p t (value 7) w)
    (hd : d∈ports p r.j) (hf : Forces t p d (!b)) : Clashes p t r b d := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
  have hn : d≠r.e := by intro ee;rw [ee] at hf;exact h.flex.2 _ hf
  have hm : d≠r.f := by
    intro e
    rw [e] at hf
    have he : Decodes t p r.f := by
      intro c
      by_cases hh : c=b
      · rw [hh];exact h.ff
      have ha : c=(!b) := by cases c <;> cases b <;> simp at hh ⊢
      rw [ha];exact hf
    have hh := (he.isolated ht).2 r.d h.ld r.distinct.2.2
    exact Finset.disjoint_left.mp hh (show r.k∈r.f.val by rw [r.edges.2.2];simp)
      (by rw [r.edges.1];simp)
  obtain ⟨l,hl,hd'⟩ := other_vertex h2
  have h3 : l≠r.i := by
    rintro rfl
    exact hn (spoke_only r.ij (by rw [hd']; simp) h2)
  have h4 : l≠r.k := by
    rintro rfl
    exact hm (spoke_only r.jk h2 (by rw [hd'];simp))
  exact ⟨h1,hf,l,by simp [Triangle.team,hl.symm,h3,h4],hd'⟩

theorem Need.many (hc : Need p t r b) (h : Live p t r b) (ht : Least p t (value 7) w) :
    Many p t r b := by
  have hn := h.flex.2 b
  unfold Forces at hn
  push Not at hn
  obtain ⟨z,hz,hd⟩ := hn
  have h1 : z r.e=(!b) := by cases b <;> cases he : z r.e <;> simp [he] at hd ⊢
  obtain ⟨d,⟨hl,hf,l,ha⟩,_⟩ := hc z hz h1
  obtain ⟨x,hx,h2,h3⟩ := ha.escape h ht hl hf
  obtain ⟨e,he,h4⟩ := hc x hx h2
  refine ⟨d,e,⟨hl,hf,l,ha⟩,he,?_⟩
  rintro rfl
  rw [h3] at h4
  cases b <;> contradiction

theorem single_many (h : Live p t r b) (ht : Least p t (value 7) w)
    (hs : SingleFree p t r.j r.e) : Many p t r b := by
  apply Need.many _ h ht
  intro z hz he
  rcases hs.trigger ht hz with hh|⟨d,hd,hf,hu⟩
  · rw [he] at hh
    cases b <;> contradiction
  exact ⟨d,clash_of h ht hd hf,hu⟩

theorem Many.degree (hm : Many p t r b) (h : Live p t r b) :
    4≤(ports p r.j).card := by
  obtain ⟨d,e,⟨hd,_,l,ha⟩,⟨he,_,m,hb⟩,hne⟩ := hm
  have h1 : d≠r.e := fun hh => ha.outer (hh ▸ r.in_team.2.1)
  have h2 : d≠r.f := fun hh => ha.outer (hh ▸ r.in_team.2.2)
  have h3 : e≠r.e := fun hh => hb.outer (hh ▸ r.in_team.2.1)
  have h4 : e≠r.f := fun hh => hb.outer (hh ▸ r.in_team.2.2)
  have hu : ({d,e,r.e,r.f}:Batch)⊆ports p r.j := by
    intro a hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hd,by rw [ha.ends];simp⟩
    · exact Finset.mem_filter.mpr ⟨he,by rw [hb.ends];simp⟩
    · exact Finset.mem_filter.mpr ⟨h.flex.1,by rw [r.edges.2.1];simp⟩
    exact Finset.mem_filter.mpr ⟨h.lf,by rw [r.edges.2.2];simp⟩
  exact le_trans (by simp [hne,h1,h2,h3,h4,r.distinct.2.1]) (Finset.card_le_card hu)


end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Opposition
