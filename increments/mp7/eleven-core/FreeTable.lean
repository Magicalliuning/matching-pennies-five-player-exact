import FreeMask
import RowExtract

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (Seq Rising Essential Encodes key pool)
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {i : Player} {d : Axis} {x y : Roll}
  {b : Bool} {n : ℕ}

def FixedColour (p : Bias) (t : Tab) (i : Player) (b : Bool) :=
  ∃ d∈ports p i, Forces t p d b

lemma missing_opp (ht : Least p t (value 7) w) (hd : Free p t d)
    (hn : ¬FixedColour p t i (!b)) :
    ∃ x, x d=(!b) ∧ coreGate p t i x=b := by
  have h0 := hd.2 b
  unfold Forces at h0
  push Not at h0
  obtain ⟨x,hx,h⟩ := h0
  refine ⟨x,?_,probe_reads ht ⟨hx,?_⟩⟩
  · cases b <;> cases h1 : x d <;> simp [h1] at h ⊢
  rintro ⟨a,ha,hh,_⟩
  exact hn ⟨a,ha,hh⟩

structure FreeList (p : Bias) (t : Tab) (i : Player) (n : ℕ) where
  v : Fin n → Axis
  inj : Function.Injective v
  mem : ∀ j, v j∈ports p i ∧ Free p t (v j)
  complete : ∀ e∈ports p i, Free p t e → ∃ j, v j=e

open Classical in
def freePorts (p : Bias) (t : Tab) (i : Player) := (ports p i).filter (Free p t)

lemma free_list (p : Bias) (t : Tab) (i : Player) :
    Nonempty (FreeList p t i (freePorts p t i).card) := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (freePorts p t i))).symm
  refine ⟨fun j => (e j).val,fun _ _ h => e.injective (Subtype.ext h),
    fun j => Finset.mem_filter.mp (e j).property,?_⟩
  intro a ha hf
  let u : ↥(freePorts p t i) := ⟨a,Finset.mem_filter.mpr ⟨ha,hf⟩⟩
  exact ⟨e.symm u,by simp [u]⟩

namespace FreeList
variable (L : FreeList p t i n)
open Classical in
def fill (L : FreeList p t i n) (z : Seq n) : Roll :=
  fun a => decide (∃ j, L.v j=a ∧ z j=true)

lemma get (z : Seq n) (j : Fin n) : L.fill z (L.v j)=z j := by
  apply Bool.eq_iff_iff.mpr
  simp only [fill,decide_eq_true_eq,L.inj.eq_iff,exists_eq_left]

def gate (L : FreeList p t i n) (z : Seq n) := coreGate p t i (L.fill z)

lemma agree (h : x ∘ L.v=y ∘ L.v) : Included p t i x y := by
  intro a ha hf hx
  obtain ⟨j,rfl⟩ := L.complete a ha hf
  exact (congrFun h j).symm.trans hx

theorem represents (x : Roll) : L.gate (x ∘ L.v)=coreGate p t i x := by
  have he : L.fill (x ∘ L.v) ∘ L.v=x ∘ L.v := funext fun j => L.get _ j
  exact le_antisymm (core_monotone (L.agree he)) (core_monotone (L.agree he.symm))

theorem rising : Bundles.Profile.Rising L.gate := by
  intro z u h hu
  have he : Included p t i (L.fill z) (L.fill u) := by
    intro a ha hf hx
    obtain ⟨j,rfl⟩ := L.complete a ha hf
    rw [L.get]
    exact h _ ((L.get z j).symm.trans hx)
  exact le_antisymm (Bool.le_true _) (hu.ge.trans (core_monotone he))

theorem essential (ht : Least p t (value 7) w) : Essential L.gate := by
  intro j
  obtain ⟨z,h0,h1⟩ := core_essential ht (L.mem j).2 (Finset.mem_filter.mp (L.mem j).1).2
  have he (a : Bool) : Function.update (z ∘ L.v) j a = Function.update z (L.v j) a ∘ L.v := by
    funext k
    by_cases hk : k=j
    · simp [hk]
    simp [hk,L.inj.ne hk]
  exact ⟨z ∘ L.v, by rw [he,he,L.represents,L.represents,h0,h1];decide⟩

def tagTest (p : Bias) (t : Tab) (i : Player) (g : Seq n → Bool) :=
  ∀ j : Fin n, ∀ b, (¬FixedColour p t i (!b)) →
    ∃ z, z j=(!b) ∧ g z=b

theorem test (ht : Least p t (value 7) w) : tagTest p t i L.gate := by
  intro j b h
  obtain ⟨z,hz,hg⟩ := missing_opp ht (L.mem j).2 h
  exact ⟨z ∘ L.v,hz,(L.represents z).trans hg⟩

theorem finite (ht : Least p t (value 7) w) (hn : n=2 ∨ n=3 ∨ n=4) :
    ∃ m∈pool n,
      (∀ z, m.testBit (key (z ∘ L.v))=coreGate p t i z) ∧
      tagTest p t i (fun z : Seq n => m.testBit (key z)) := by
  obtain ⟨m,hm,hg⟩ := Bundles.Profile.encode hn L.rising (L.essential ht)
  exact ⟨m,hm,fun z => (hg _).trans (L.represents z),by
    rw [show (fun z => m.testBit (key z))=L.gate from funext hg]
    exact L.test ht⟩

end FreeList
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
