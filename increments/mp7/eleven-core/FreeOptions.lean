import FreeTable

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (key key_tags pool key_image key_bit test_mono Rising on off)
noncomputable section

def forcePresent (p : Bias) (t : Tab) (i : Player) (b : Bool) : Bool := by
  classical
  exact decide (FixedColour p t i b)

lemma force_iff {p : Bias} {t : Tab} {i : Player} {b : Bool} :
    forcePresent p t i b=true ↔ FixedColour p t i b := by
  classical
  simp [forcePresent]

def freeOK (n : ℕ) (a b : Bool) (m : ℕ) :=
  (List.range n).all fun j =>
    (a || !(m.testBit (2^j))) && (b || m.testBit (2^n-1-2^j))

def freeBook (n : ℕ) (a b : Bool) := (pool n).filter (freeOK n a b)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
lemma freeBook_count :
    (freeBook 2 false false).length=0 ∧ (freeBook 2 true false).length=1 ∧
    (freeBook 2 false true).length=1 ∧ (freeBook 2 true true).length=2 ∧
    (freeBook 3 false false).length=1 ∧ (freeBook 3 true false).length=5 ∧
    (freeBook 3 false true).length=5 ∧ (freeBook 3 true true).length=9 ∧
    (freeBook 4 false false).length=60 ∧ (freeBook 4 true false).length=87 ∧
    (freeBook 4 false true).length=87 ∧ (freeBook 4 true true).length=114 := by
  decide

namespace FreeList
variable {p : Bias} {t : Tab} {w : ℝ} {i : Player} {n : ℕ} (L : FreeList p t i n)

lemma off_true (ht : Least p t (value 7) w) (j : Fin n)
    (hn : forcePresent p t i false=false) : L.gate (off j)=true := by
  have hh : ¬FixedColour p t i false := fun h => Bool.false_ne_true (hn.symm.trans (force_iff.mpr h))
  obtain ⟨z,hz,h1⟩ := L.test ht j true hh
  apply L.rising z _ _ h1
  intro k hk
  exact decide_eq_true (show k≠j by rintro rfl;rw [hk] at hz;contradiction)

lemma on_false (ht : Least p t (value 7) w) (j : Fin n)
    (hn : forcePresent p t i true=false) : L.gate (on j)=false := by
  have hh : ¬FixedColour p t i true := fun h => Bool.false_ne_true (hn.symm.trans (force_iff.mpr h))
  obtain ⟨z,hz,h1⟩ := L.test ht j false hh
  have hl : ∀ k, on j k=true → z k=true := by
    intro k hk
    have h : k=j := of_decide_eq_true hk
    exact h.symm ▸ hz
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (h1.symm.trans (L.rising _ z hl h))

theorem selected (ht : Least p t (value 7) w) (hn : n=2 ∨ n=3 ∨ n=4) :
    ∃ m∈freeBook n (forcePresent p t i true) (forcePresent p t i false),
      ∀ z, m.testBit (key (z ∘ L.v))=coreGate p t i z := by
  obtain ⟨m,hm,h1⟩ := Bundles.Profile.encode hn L.rising (L.essential ht)
  refine ⟨m,List.mem_filter.mpr ⟨hm,List.all_eq_true.mpr ?_⟩,
    fun z => (h1 _).trans (L.represents z)⟩
  intro j hj
  let k : Fin n := ⟨j,List.mem_range.mp hj⟩
  have ho := key_tags hn k
  change ((forcePresent p t i true || !m.testBit (2^k.val)) &&
    (forcePresent p t i false || m.testBit (2^n-1-2^k.val)))=true
  rw [←ho.1,←ho.2,h1,h1,Bool.and_eq_true]
  constructor
  · cases he : forcePresent p t i true
    · rw [L.on_false ht k he];rfl
    rfl
  cases he : forcePresent p t i false
  · rw [L.off_true ht k he];rfl
  rfl

lemma single (ht : Least p t (value 7) w) (L : FreeList p t i 1) :
    Mixed p t i ∧ ∀ z,coreGate p t i z=z (L.v 0) := by
  have hh : SingleFree p t i (L.v 0) := by
    refine ⟨(L.mem 0).2,(Finset.mem_filter.mp (L.mem 0).1).2,?_⟩
    intro d hd he
    obtain ⟨k,rfl⟩ := L.complete d hd he
    rw [Subsingleton.elim k 0]
  refine ⟨hh.mixed ht,?_⟩
  intro z
  obtain ⟨y,h⟩ := L.essential ht 0
  have hu (b : Bool) : Function.update y 0 b=(fun _ => b) := by
    funext j
    rw [Subsingleton.elim j 0,Function.update_self]
  rw [hu,hu] at h
  have ha : L.gate (fun _ => false)=false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    exact h (hc.trans (L.rising _ _ (fun _ _ => rfl) hc).symm)
  have hb : L.gate (fun _ => true)=true := by
    cases he : L.gate (fun _ => true)
    · exact (h (ha.trans he.symm)).elim
    rfl
  have heq : z ∘ L.v=fun _ => z (L.v 0) := by
    funext j
    rw [Subsingleton.elim j 0];rfl
  rw [←L.represents,heq]
  cases z (L.v 0)
  · exact ha
  exact hb

end FreeList
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
