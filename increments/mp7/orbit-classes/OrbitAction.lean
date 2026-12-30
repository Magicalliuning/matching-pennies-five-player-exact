import OrbitMove
import OrbitStore

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open Bundles.Masks (Layout Idx X Present state Can atEntry Tuple tuple tupleMatch Store)
open Bundles.Profile (Rows Entry book)
open OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Quotient (Refines)
variable {L : Layout} {k : ℕ}

structure Chart where
  a : Sym
  invert : Bool
  lookup : Fin 5 → Entry → Entry

def goodChart (L : Layout) (m : Chart) :=
  isValid L m.a && (List.finRange 5).all fun i =>
    (book (L.d (m.a.perm i))).all fun r =>
      localTest L m.a m.invert i r (m.lookup i r)

def Chart.transform (m : Chart) (R : Rows) : Rows := fun i => m.lookup i (R (m.a.perm i))

def Charts (L : Layout) (G : ℕ → Chart) := ∀ j,goodChart L (G j)=true

def Stored (L : Layout) (R : Rows) := ∀ i, R i∈book (L.d i)

theorem local_data {m : Chart} (h : goodChart L m=true) {R : Rows} (hr : Stored L R) :
    Valid L m.a ∧ ∀ i,localTest L m.a m.invert i (R (m.a.perm i)) (m.transform R i)=true := by
  rw [goodChart,Bool.and_eq_true] at h
  exact ⟨from_valid h.1,fun i => List.all_eq_true.mp
    (List.all_eq_true.mp h.2 i (List.mem_finRange _)) _ (hr _)⟩

theorem chart_sound (hp : Present L) (hl : localSpec L) {m : Chart}
    (h : goodChart L m=true) {R : Rows} (hr : Stored L R) :
    ∃ (σ : Equiv.Perm Idx) (b : Bool),
      Refines σ b (state L R hp) (state L (m.transform R) hp) := by
  obtain ⟨ha,hc⟩ := local_data h hr
  refine ⟨asPerm m.a ha,m.invert,?_,?_⟩
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ha.2.2.1 i).symm.trans (Finset.mem_filter.mp hi).2⟩
  intro s x hx
  apply (Bundles.Masks.assembly L _ _ _).mpr
  intro i
  exact local_sound hl ha (hc i) x s ((Bundles.Masks.assembly L R _ _).mp hx (m.a.perm i))

variable {E : List Tuple} {G : ℕ → Chart} {Z : Store L E}

def Reached (L : Layout) (hp : Present L) (E : List Tuple) (R : Rows) :=
  Can L R ∨ ∃ U∈E, ∃ (σ : Equiv.Perm Idx) (b : Bool),
    Refines σ b (state L R hp) (state L U.rows hp)

def route (G : ℕ → Chart) (Z : Store L E) (R : Rows) (hint : ℕ) :=
  tupleMatch (tuple ((G (hint%256)).transform R)) (Z.get (hint/256))

lemma hit_sound {R : Rows} {h : ℕ} (hp : Present L) (hl : localSpec L) (ha : Charts L G)
    (hr : Stored L R) (h0 : route G Z R h=true) : Reached L hp E R := by
  obtain ⟨σ,b,hb⟩ := chart_sound hp hl (ha (h%256)) hr
  have he := congrArg Tuple.rows (Bundles.Masks.same_tuple h0)
  rw [Bundles.Masks.row_eq] at he
  rw [he] at hb
  rcases Z.ok (h/256) with hc|hc
  · exact .inl (Bundles.Masks.reuse hb hc)
  exact .inr ⟨_,hc,σ,b,hb⟩

/-- The last coordinate varies fastest. A packed hint supplies one
chart and one row reference for each tuple. -/
def checkCourse (G : ℕ → Chart) (Z : Store L E) : List Rows → ℕ → Bool
  | [],_ => true
  | r::rs,num => route G Z r (num%16777216) && checkCourse G Z rs (num >>> 24)

theorem checked {xs : List Rows} {u : ℕ} (hp : Present L) (hl : localSpec L)
    (ha : Charts L G) (h : checkCourse G Z xs u=true) :
    ∀ R∈xs,Stored L R → Reached L hp E R := by
  induction xs generalizing u with
  | nil => simp
  | cons a xs ih =>
    rw [checkCourse,Bool.and_eq_true] at h
    intro R hR hr
    rcases List.mem_cons.mp hR with rfl|hR
    · exact hit_sound hp hl ha hr h.1
    exact ih h.2 R hR hr

end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
