import LabelPerm

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Layout Idx)
open Bundles.Profile (turn localLabels book in_bucket signCode bucket)
noncomputable section

def col (b : Bool) : ℕ := if b then 1 else 2

structure Quad where
  a : Idx
  b : Idx
  c : Idx
  d : Idx

def Square (q : Quad) :=
  q.a≠q.b ∧ q.a≠q.c ∧ q.a≠q.d ∧ q.b≠q.c ∧ q.b≠q.d ∧ q.c≠q.d ∧
  Disjoint (wire q.a).val (wire q.b).val ∧ Disjoint (wire q.c).val (wire q.d).val ∧
  (wire q.a).val ∪ (wire q.b).val = (wire q.c).val ∪ (wire q.d).val

def Mono (z : Tags) (q : Quad) (b : Bool) :=
  z q.a=col b ∧ z q.b=col b ∧ z q.c=col b ∧ z q.d=col b

def MixedAt (z : Tags) (i : Fin 5) (j : Idx) (b : Bool) :=
  ∃ k : Idx, i∈(wire k).val ∧ j≠k ∧ z k=col (!b)

def Clean (z : Tags) :=
  (∀ q, Square q → ∀ b, ¬Mono z q b) ∧
  (∀ j b, z j=col b → ∃ i∈(wire j).val, ¬MixedAt z i j b)

variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout}

lemma required {D : Frame p r L} {c b : Bool} {j : Idx} (h : paint D t c j=col b) :
    D.e j∈live p ∧ Forces t p (D.e j) (turn c b) := by
  classical
  by_cases ha : L.live j=true
  · refine ⟨D.liveAt j ha,?_⟩
    simp only [paint,if_pos ha,tag_value] at h
    cases b <;> unfold col at h <;> split_ifs at h <;> first | assumption | contradiction | omega
  cases b <;> simp [paint,ha,col] at h

lemma send_disjoint (D : Frame p r L) {i j : Idx} (hd : Disjoint (wire i).val (wire j).val) :
    Disjoint (D.e i).val (D.e j).val := by
  rw [D.ends,D.ends]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hy
  exact Finset.disjoint_left.mp hd ha (D.vInj he ▸ hb)

def send_square (D : Frame p r L) (q : Quad) (hq : Square q) : SquareEdges := by
  have h1 := hq.1
  have h2 := hq.2.1
  have h3 := hq.2.2.1
  have h4 := hq.2.2.2.1
  have h5 := hq.2.2.2.2.1
  have h6 := hq.2.2.2.2.2.1
  have h7 := hq.2.2.2.2.2.2.1
  have h8 := hq.2.2.2.2.2.2.2.1
  have h9 := hq.2.2.2.2.2.2.2.2
  exact ⟨D.e q.a,D.e q.b,D.e q.c,D.e q.d,D.inj.ne h1,D.inj.ne h2,D.inj.ne h3,
    D.inj.ne h4,D.inj.ne h5,D.inj.ne h6,send_disjoint D h7,send_disjoint D h8,
    by rw [D.ends,D.ends,D.ends,D.ends,←Finset.image_union,←Finset.image_union,h9]⟩

lemma no_square (ht : Least p t (value 7) w) (D : Frame p r L) (c : Bool)
    (q : Quad) (hq : Square q) (b : Bool) : ¬Mono (paint D t c) q b := by
  rintro ⟨a,e,l,f⟩
  let Q := send_square D q hq
  have h (j) (hj : j∈Q.axes) : j∈live p ∧ Forces t p j (turn c b) := by
    change j∈({D.e q.a,D.e q.b,D.e q.c,D.e q.d} : Finset Axis) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact required a
    · exact required e
    · exact required l
    exact required f
  exact Q.impossible ht (b:=turn c b) ⟨fun _ hj => (h _ hj).1,fun j hj => (h j hj).2⟩

theorem clean_paint (ht : Least p t (value 7) w) (D : Frame p r L) (c : Bool) :
    Clean (paint D t c) := by
  refine ⟨no_square ht D c,?_⟩
  intro j b hj
  obtain ⟨hm,hf⟩ := required hj
  obtain ⟨i,hi,he⟩ := Wire.forced_endpoint ht hm hf
  rw [D.ends] at hi
  obtain ⟨i,hVi,rfl⟩ := Finset.mem_image.mp hi
  refine ⟨i,hVi,?_⟩
  rintro ⟨k,hk,hn,hc⟩
  obtain ⟨ha,hb⟩ := required hc
  apply he (D.e k) (Finset.mem_filter.mpr ⟨ha,(D.incidence i k).mpr hk⟩)
    (D.inj.ne (Ne.symm hn))
  rw [show (!(turn c b))=turn c (!b) by cases c <;> cases b <;> rfl]
  exact hb

def localOptions (L : Layout) (z : Tags) (i : Fin 5) :=
  bucket (L.d i) (signCode (L.d i) (fun j => z (L.pos i j)))

def Config (L : Layout) (z : Tags) (R : Bundles.Profile.Rows) :=
  ∀ i, R i∈localOptions L z i

theorem options (ht : Least p t (value 7) w) (D : Frame p r L) (hs : localSpec L)
    (c : Bool) :
    (∀ j,paint D t c j<3) ∧ ∃ R, Config L (paint D t c) R ∧ Signed D t c R := by
  obtain ⟨R,hr,hc,hm⟩ := signed_extract ht D c
  have eq (i : Fin 5) :
      localLabels (L.d i) (R i) = fun j => paint D t c (L.pos i j) := by
    funext j
    rw [paint,if_pos (D.covers i j).1]
    exact hc i j
  have hu (i : Fin 5) := in_bucket (Or.inr (D.degree i)) (hr i)
  refine ⟨?_,R,?_,hm⟩
  · intro j
    by_cases hj : L.live j=true
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [(wire j).property];decide : 0<(wire j).val.card)
      obtain ⟨l,rfl⟩ := hs.2.2.2 i j hj hi
      have h0 := (hu i).1 l
      rw [eq i] at h0
      exact h0
    simp [paint,hj]
  intro i
  have h0 := (hu i).2
  rw [eq i] at h0
  exact h0

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
