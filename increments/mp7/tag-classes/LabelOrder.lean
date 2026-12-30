import MaskWitness
import RouteBucket
import SquareCorner

/-! For a fixed seven-player witness, choose either orientation of both
events before taking the two local projections. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Idx X Layout state Present nine ten)
open Bundles.Profile (Rows colour label book turn twist Covers Oriented Tight)
noncomputable section

def invert (c : Bool) (x : Roll) : Roll := fun d => turn c (x d)
def sideWin (p : Bias) (t : Tab) (c b : Bool) (z : Roll) :=
  Wins t p (turn c b) (invert c z)

def tag (p : Bias) (t : Tab) (c : Bool) (d : Axis) :=
  label (sideWin p t c true) (sideWin p t c false) d

lemma involution (c : Bool) (z : Roll) : invert c (invert c z)=z := by
  funext j
  exact Bundles.Quotient.turn_twice c _

lemma side_iff {p : Bias} {t : Tab} {b c : Bool} {z : Roll} :
    sideWin p t c (turn c b) (invert c z) ↔ Wins t p b z := by
  rw [sideWin,involution,Bundles.Quotient.turn_twice]

open Classical in
lemma tag_value (p : Bias) (t : Tab) (c : Bool) (d : Axis) :
    tag p t c d = (if Forces t p d (turn c true) then 1 else 0) +
      (if Forces t p d (turn c false) then 2 else 0) := by
  classical
  have hh (b : Bool) : (∀ x, sideWin p t c b x → x d=b) ↔ Forces t p d (turn c b) := by
    constructor
    · intro h x hx
      have he := h (invert c x) (show Wins t p (turn c b) (invert c (invert c x)) by
        rwa [involution])
      rw [←he]
      exact (Bundles.Quotient.turn_twice c (x d)).symm
    intro h x hx
    have he : turn c (x d)=turn c b := h (invert c x) hx
    exact (Bundles.Quotient.turn_twice c (x d)).symm.trans
      ((congrArg (turn c) he).trans (Bundles.Quotient.turn_twice c b))
  simp only [tag,label,hh]

variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout} {R : Rows}

def Signed (D : Frame p r L) (t : Tab) (c : Bool) (R : Rows) :=
  ∀ b x, sideWin p t c b x →
    Bundles.Masks.read (Bundles.Masks.assemble L R b) (x ∘ D.e)=true

theorem signed_extract (h : Least p t (value 7) w) (D : Frame p r L) (c : Bool) :
    ∃ R, (∀ i,R i∈book (L.d i)) ∧
      (∀ i (j : Fin (L.d i)), Bundles.Profile.colour (L.d i) (R i).1 (R i).2 j.val=
        tag p t c (D.e (L.pos i j))) ∧ Signed D t c R := by
  let v := fun i => D.e ∘ L.pos i
  have ho (i : Fin 5) : Oriented (sideWin p t c true) (sideWin p t c false) (v i) := by
    intro x y hx hy
    cases c
    · obtain ⟨d,hd,hi,h1,h2⟩ := Wins.hit (x:=x) (y:=y) hx hy h.admissible (D.v i)
      obtain ⟨j,hj⟩ := D.all i d hd hi
      exact ⟨j,by simp [Bundles.Profile.Hit,v,hj,h1,h2]⟩
    obtain ⟨d,hd,hi,h1,h2⟩ := Wins.hit (x:=invert true y) (y:=invert true x) hy hx h.admissible (D.v i)
    obtain ⟨j,hj⟩ := D.all i d hd hi
    simp [invert,turn] at h1 h2
    exact ⟨j,by simp [Bundles.Profile.Hit,v,hj,h1,h2]⟩
  have ht (i : Fin 5) : Tight (sideWin p t c true) (sideWin p t c false) (v i) := by
    intro j
    obtain ⟨hs,hi⟩ := D.covers i j
    obtain ⟨x,y,hx,hy,_,he⟩ := h.alone (D.liveAt _ hs) hi
    have hh (k) (hk : k≠j) : ¬Bundles.Profile.Hit x y (v i k) := by
      obtain ⟨hs',hi'⟩ := D.covers i k
      exact he _ (D.liveAt _ hs') hi' (fun e => hk (D.distinct i (D.inj e)))
    cases c
    · exact ⟨x,y,hx,hy,hh⟩
    refine ⟨invert true y,invert true x,?_,?_,?_⟩
    · rw [sideWin,involution];exact hy
    · rw [sideWin,involution];exact hx
    intro k hk h0
    apply hh k hk
    simpa [Bundles.Profile.Hit,invert,turn,and_comm] using h0
  choose R hr hc using fun i => Bundles.Profile.select (.inr (D.degree i)) (ho i) (ht i)
  refine ⟨R,hr,fun i => (hc i).data,?_⟩
  intro b x hx
  apply (Bundles.Masks.assembly _ _ _ _).mpr
  intro i
  cases b
  · exact (hc i).tails x hx
  exact (hc i).heads x hx

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
