import NoFree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
def Free (p : Bias) (t : Tab) (d : Axis) := d ∈ live p ∧ ∀ b, ¬Forces t p d b
def SingleFree (p : Bias) (t : Tab) (i : Player) (d : Axis) :=
  Free p t d ∧ i ∈ d.val ∧ ∀ e ∈ ports p i, Free p t e → e=d
def Mixed (p : Bias) (t : Tab) (i : Player) :=
  ∀ b, ∃ a ∈ ports p i, Forces t p a b

variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {i : Player} {b : Bool} {x y : Roll}

lemma hit_colour (h : Least p t (value 7) w) (i : Player)
    (hx : Wins t p b x) (hy : Wins t p (!b) y) :
    ∃ a ∈ ports p i, x a=b ∧ y a=(!b) := by
  cases b
  · obtain ⟨a,ha,hi,hy',hx'⟩ := Wins.hit hy hx h.admissible i
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,hx',hy'⟩
  · obtain ⟨a,ha,hi,hx',hy'⟩ := Wins.hit hx hy h.admissible i
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,hx',hy'⟩

lemma alone_colour (h : Least p t (value 7) w) (hd : d ∈ live p) (hi : i ∈ d.val) (b : Bool) :
    ∃ x y, Wins t p b x ∧ Wins t p (!b) y ∧ x d=b ∧ y d=(!b) ∧
      ∀ a ∈ ports p i, a≠d → x a=b → y a ≠ (!b) := by
  obtain ⟨x,y,hx,hy,⟨hxd,hyd⟩,he⟩ := h.alone hd hi
  cases b
  · refine ⟨y,x,hy,hx,hyd,hxd,?_⟩
    intro a ha hn h1 h2
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
    exact he a ha hi hn ⟨h2,h1⟩
  · refine ⟨x,y,hx,hy,hxd,hyd,?_⟩
    intro a ha hn h1 h2
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
    exact he a ha hi hn ⟨h1,h2⟩

lemma SingleFree.trigger (s : SingleFree p t i d) (h : Least p t (value 7) w)
    (hx : Wins t p b x) : x d=b ∨
    ∃ a ∈ ports p i, Forces t p a (!b) ∧ x a=b := by
  obtain ⟨u,v,hu,hv,_,_,he⟩ := alone_colour h s.1.1 s.2.1 b
  obtain ⟨e,hel,hxe,hve⟩ := hit_colour h i hx hv
  by_cases hd : e=d
  · exact .inl (hd ▸ hxe)
  have hn : ¬Forces t p e b := fun h0 => he e hel hd (h0 u hu) hve
  have hf : Forces t p e (!b) := by
    by_contra ha
    apply hd
    refine s.2.2 e hel ⟨(Finset.mem_filter.mp hel).1,?_⟩
    intro c
    cases b <;> cases c
    · exact hn
    · exact ha
    · exact ha
    · exact hn
  exact .inr ⟨e,hel,hf,hxe⟩

theorem SingleFree.mixed (s : SingleFree p t i d) (h : Least p t (value 7) w) :
    Mixed p t i := by
  intro b
  have hn := s.1.2 (!b)
  unfold Forces at hn
  push Not at hn
  obtain ⟨z,hz,hd⟩ := hn
  obtain ⟨e,he,ht,_⟩ := (s.trigger h hz).resolve_left hd
  rw [Bool.not_not] at ht
  exact ⟨e,he,ht⟩

lemma plain_of_no_incidence (h : Least p t (value 7) w)
    (hn : ∀ d ∈ ports p i, ¬Free p t d) :
    Plain p t i true ∨ Plain p t i false := by
  by_contra h0
  obtain ⟨h1,h2⟩ := not_or.mp h0
  unfold Plain at h1 h2
  push Not at h1 h2
  obtain ⟨d,hd,hu⟩ := h1
  obtain ⟨e,he,hv⟩ := h2
  obtain ⟨hd,hi⟩ := Finset.mem_filter.mp hd
  obtain ⟨he,hj⟩ := Finset.mem_filter.mp he
  obtain ⟨x,y,hx,hy,_,ha⟩ := h.alone hd hi
  obtain ⟨u,v,hs,hr,_,hb⟩ := h.alone he hj
  obtain ⟨a,hc,hj',h3,h4⟩ := hs.hit hy h.admissible i
  refine hn a (Finset.mem_filter.mpr ⟨hc,hj'⟩) ⟨hc,?_⟩
  intro b hh
  cases b
  · have hae : a≠e := fun heq => hv (heq ▸ hh)
    exact hb a hc hj' hae ⟨h3,hh v hr⟩
  · have had : a≠d := fun heq => hu (heq ▸ hh)
    exact ha a hc hj' had ⟨hh x hx,h4⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
