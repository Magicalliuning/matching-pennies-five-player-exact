import TriangleGate
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {r : Triangle} {d e : Axis} {i : Player}

def Hits (d : Axis) (x y : Roll) := x d=true ∧ y d=false
def CrossPair (t : Tab) (p : Bias) (d e : Axis) :=
  ∀ x y, Wins t p true x → Wins t p false y → Hits d x y ∨ Hits e x y

lemma CrossPair.sides (h : CrossPair t p d e) :
    (Forces t p d true ∨ Forces t p e false) ∧ (Forces t p e true ∨ Forces t p d false) := by
  constructor
  · by_cases hd : Forces t p d true
    · exact .inl hd
    unfold Forces at hd
    push Not at hd
    obtain ⟨x,hx,hxd⟩ := hd
    exact .inr fun y hy => ((h x y hx hy).resolve_left fun he => hxd he.1).2
  · by_cases he : Forces t p e true
    · exact .inl he
    unfold Forces at he
    push Not at he
    obtain ⟨x,hx,hxe⟩ := he
    exact .inr fun y hy => ((h x y hx hy).resolve_right fun hd => hxe hd.1).2

lemma CrossPair.singles (h : CrossPair t p d e) (hl : Least p t (value 7) w)
    {z : Roll} (hz : Wins t p b z) : z d=b ∨ z e=b := by
  cases b
  · obtain ⟨x,hx⟩ := hl.winning true
    exact (h x z hx hz).imp (fun h => h.2) (fun h => h.2)
  · obtain ⟨y,hy⟩ := hl.winning false
    exact (h z y hz hy).imp (fun h => h.1) (fun h => h.1)

lemma cross_of_local (ht : Admissible t)
    (hi : ∀ a ∈ live p, i ∈ a.val → a=d ∨ a=e) : CrossPair t p d e := by
  intro x y hx hy
  obtain ⟨a,ha,h1,hx',hy'⟩ := hx.hit hy ht i
  rcases hi a ha h1 with rfl|rfl
  · exact .inl ⟨hx',hy'⟩
  · exact .inr ⟨hx',hy'⟩

def Triangle.Covers (r : Triangle) (t : Tab) (p : Bias) :=
  CrossPair t p r.d r.e ∧ CrossPair t p r.e r.f ∧ CrossPair t p r.f r.d

def Closed (p : Bias) (G : Team) :=
  ∀ a ∈ live p, ∀ i ∈ G, i ∈ a.val → a.val ⊆ G

lemma Triangle.covers_of_closed (ht : Admissible t) (hc : Closed p r.team) : r.Covers t p := by
  have hu (i : Player) (hi : i ∈ r.team) (d e : Axis) (h : r.Two i d e) :
      CrossPair t p d e :=
    cross_of_local ht (i:=i) (fun a ha h' => h a (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hc a ha i hi h'⟩) h')
  exact ⟨hu _ (by simp [Triangle.team]) _ _ r.as_two.1,
    hu _ (by simp [Triangle.team]) _ _ r.as_two.2.1,hu _ (by simp [Triangle.team]) _ _ r.as_two.2.2⟩

lemma incompatible (hl : BenchmarkSize t p) (h : d ≠ e) (hd : i ∈ d.val) (he : i ∈ e.val) :
    Forces t p d true → Forces t p d false → Forces t p e true → Forces t p e false → False := by
  intro h1 h2 h3 h4
  exact Finset.disjoint_left.mp (disjoint_decoders hl (d:=d) (e:=e)
    (by intro b;cases b;exact h2;exact h1) (by intro b;cases b;exact h4;exact h3) h) hd he

lemma triple_logic {a b c d e f : Prop}
    (h : (a ∨ e) ∧ (b ∨ d)) (j : (b ∨ f) ∧ (c ∨ e)) (k : (c ∨ d) ∧ (a ∨ f))
    (l : a → d → b → e → False) (m : b → e → c → f → False) (n : c → f → a → d → False) :
    (a ∧ b ∧ c) ∨ (d ∧ e ∧ f) := by
  by_cases ha : a
  · by_cases hb : b
    · by_cases hc : c
      · exact .inl ⟨ha,hb,hc⟩
      · exact False.elim (l ha (k.1.resolve_left hc) hb (j.2.resolve_left hc))
    have hd := h.2.resolve_left hb
    have hf := j.1.resolve_left hb
    exact .inr ⟨hd,j.2.resolve_left (fun hc => n hc hf ha hd),hf⟩
  have he := h.1.resolve_left ha
  have hf := k.2.resolve_left ha
  by_cases hd : d
  · exact .inr ⟨hd,he,hf⟩
  exact False.elim (m (h.2.resolve_right hd) he (k.1.resolve_right hd) hf)

theorem Triangle.Covers.certified (hc : r.Covers t p) (hl : Least p t (value 7) w) :
    ∃ b, r.Certified t p b := by
  have h1 := incompatible hl.size r.distinct.1 (i:=r.i) (by rw [r.edges.1];simp)
    (by rw [r.edges.2.1];simp)
  have h2 := incompatible hl.size r.distinct.2.1 (i:=r.j) (by rw [r.edges.2.1];simp)
    (by rw [r.edges.2.2];simp)
  have h3 := incompatible hl.size r.distinct.2.2 (i:=r.k) (by rw [r.edges.2.2];simp)
    (by rw [r.edges.1];simp)
  have hh (b : Bool) (h : Forces t p r.d b ∧ Forces t p r.e b ∧ Forces t p r.f b) :
      r.Certified t p b :=
    ⟨fun z hz => ⟨h.1 _ hz,h.2.1 _ hz,h.2.2 _ hz⟩,fun z hz =>
      ⟨hc.1.singles hl hz,hc.2.1.singles hl hz,hc.2.2.singles hl hz⟩⟩
  rcases triple_logic hc.1.sides hc.2.1.sides hc.2.2.sides h1 h2 h3 with h|h
  · exact ⟨true,hh true h⟩
  · exact ⟨false,hh false h⟩

theorem Triangle.Covers.bound (hc : r.Covers t p) (hl : Least p t (value 7) w)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x) :
    value 7 ≤ headScore 2 x (pairBias x) := by
  obtain ⟨b,hb⟩ := hc.certified hl
  have hu := hb.bound hx he
  rwa [hl.balancedH,hl.balancedT,min_self] at hu

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
