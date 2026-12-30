import SyncWitness

/-! Separate globally forced inputs from the free Boolean function at
each vertex. The same construction applies to non-paired optima. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {i : Player} {d : Axis} {x y : Roll} {b : Bool}

def Trigger (p : Bias) (t : Tab) (i : Player) (b : Bool) (x : Roll) :=
  ∃ d∈ports p i, Forces t p d (!b) ∧ x d=b

def Probe (p : Bias) (t : Tab) (i : Player) (b : Bool) (x : Roll) :=
  Wins t p b x ∧ ¬Trigger p t i b x

def Included (p : Bias) (t : Tab) (i : Player) (x y : Roll) :=
  ∀ d∈ports p i, Free p t d → x d=true → y d=true

lemma Included.refl (p : Bias) (t : Tab) (i : Player) (x : Roll) : Included p t i x x :=
  fun _ _ _ => id

lemma Included.trans {z : Roll} (h : Included p t i x y) (g : Included p t i y z) :
    Included p t i x z :=
  fun d hd hf hx => g d hd hf (h d hd hf hx)

lemma probe_difference (ht : Least p t (value 7) w) (hx : Probe p t i true x)
    (hy : Probe p t i false y) : ¬Included p t i x y := by
  intro h
  obtain ⟨d,hd,h1,h2⟩ := hit_colour ht i hx.1 hy.1
  have hfree : Free p t d := by
    refine ⟨(Finset.mem_filter.mp hd).1,?_⟩
    intro b hf
    cases b
    · exact hx.2 ⟨d,hd,hf,h1⟩
    exact hy.2 ⟨d,hd,hf,h2⟩
  exact Bool.false_ne_true (h2.symm.trans (h d hd hfree h1))

open Classical in
def coreGate (p : Bias) (t : Tab) (i : Player) (x : Roll) : Bool :=
  decide (∃ z, Probe p t i true z ∧ Included p t i z x)

open Classical in
lemma core_true : coreGate p t i x=true ↔ ∃ z, Probe p t i true z ∧ Included p t i z x :=
  decide_eq_true_iff

lemma core_monotone (h : Included p t i x y) : coreGate p t i x ≤ coreGate p t i y := by
  cases hx : coreGate p t i x
  · exact Bool.false_le _
  obtain ⟨z,hz,he⟩ := core_true.mp hx
  rw [core_true.mpr ⟨z,hz,he.trans h⟩]

lemma probe_reads (ht : Least p t (value 7) w) (hx : Probe p t i b x) :
    coreGate p t i x=b := by
  cases b
  · apply Bool.eq_false_iff.mpr
    intro h0
    obtain ⟨z,hz,he⟩ := core_true.mp h0
    exact probe_difference ht hz hx he
  exact core_true.mpr ⟨x,hx,Included.refl _ _ _ _⟩

def Pass (p : Bias) (t : Tab) (i : Player) (b : Bool) (x : Roll) :=
  (∀ d∈ports p i, Forces t p d b → x d=b) ∧
  (Trigger p t i b x ∨ coreGate p t i x=b)

lemma passes (ht : Least p t (value 7) w) (hx : Wins t p b x) (i : Player) :
    Pass p t i b x :=
  ⟨fun _ _ h => h x hx,or_iff_not_imp_left.mpr fun h => probe_reads ht ⟨hx,h⟩⟩

lemma pass_hit (hx : Pass p t i true x) (hy : Pass p t i false y) :
    ∃ d∈ports p i, x d=true ∧ y d=false := by
  rcases hx.2 with ⟨d,hd,hf,hx'⟩|h1
  · exact ⟨d,hd,hx',hy.1 d hd hf⟩
  rcases hy.2 with ⟨d,hd,hf,hy'⟩|h2
  · exact ⟨d,hd,hx.1 d hd hf,hy'⟩
  by_contra! h
  have hv : Included p t i x y := by
    intro d hd _ hx'
    cases he : y d
    · exact (h d hd hx' he).elim
    rfl
  have he := core_monotone hv
  rw [h1,h2] at he
  exact (by decide : ¬true≤false) he

theorem winning_iff (ht : Least p t (value 7) w) (hx : 0<mass p x) (b : Bool) :
    Wins t p b x ↔ ∀ i, Pass p t i b x := by
  refine ⟨fun h => passes ht h,fun h => maximal ht hx ?_⟩
  intro i y hy
  cases b
  · obtain ⟨d,hd,h1,h2⟩ := pass_hit (passes ht hy i) (h i)
    exact ⟨d,hd,h2,h1⟩
  exact pass_hit (h i) (passes ht hy i)

lemma pivot_free (ht : Least p t (value 7) w) (hd : Free p t d) (hi : i∈d.val) :
    ∃ x y, Probe p t i true x ∧ Probe p t i false y ∧ x d=true ∧ y d=false ∧
      ∀ e∈ports p i, e≠d → x e=true → y e=true := by
  obtain ⟨x,y,hx,hy,⟨h1,h2⟩,h⟩ := ht.alone hd.1 hi
  refine ⟨x,y,⟨hx,?_⟩,⟨hy,?_⟩,h1,h2,?_⟩
  · rintro ⟨e,he,hf,hb⟩
    have hn : e≠d := fun h0 => hd.2 false (h0 ▸ hf)
    obtain ⟨ha,hi'⟩ := Finset.mem_filter.mp he
    exact h e ha hi' hn ⟨hb,hf y hy⟩
  · rintro ⟨e,he,hf,hb⟩
    have hn : e≠d := fun h0 => hd.2 true (h0 ▸ hf)
    obtain ⟨ha,hi'⟩ := Finset.mem_filter.mp he
    exact h e ha hi' hn ⟨hf x hx,hb⟩
  intro e he hn hh
  obtain ⟨ha,hi'⟩ := Finset.mem_filter.mp he
  cases hb : y e
  · exact (h e ha hi' hn ⟨hh,hb⟩).elim
  rfl

theorem core_essential (ht : Least p t (value 7) w) (hd : Free p t d) (hi : i∈d.val) :
    ∃ z, coreGate p t i (Function.update z d false)=false ∧
      coreGate p t i (Function.update z d true)=true := by
  obtain ⟨x,y,hx,hy,h1,_,h⟩ := pivot_free ht hd hi
  have he : Included p t i (Function.update x d false) y := by
    intro e he _ ha
    by_cases hn : e=d
    · simp [hn] at ha
    rw [Function.update_of_ne hn] at ha
    exact h e he hn ha
  refine ⟨x,?_,?_⟩
  · exact le_antisymm ((core_monotone he).trans_eq (probe_reads ht hy)) (Bool.false_le _)
  have e : Function.update x d true = x := by rw [← h1, Function.update_eq_self]
  rw [e]
  exact probe_reads ht (b:=true) hx

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
