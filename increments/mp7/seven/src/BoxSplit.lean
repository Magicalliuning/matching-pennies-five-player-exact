import BoxLaw
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim

open Petal
def halve (B : Region) (c : Coord) (side : Bool) : Region :=
  let f := if side then Segment.R else Segment.L
  match c with
  | .prob => {B with x:=f B.x}
  | .arm => {B with y:=f B.y}
  | .mass => {B with z:=f B.z}
  | .gap => {B with u:=f B.u}

lemma split {P : Point} {B : Region} (hb : Law.on B P) (c : Coord) :
    Law.on (halve B c false) P ∨ Law.on (halve B c true) P := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  cases c
  · exact (Segment.split (r:=B.x) h1).imp (fun h => ⟨h,h2,h3,h4⟩) (fun h => ⟨h,h2,h3,h4⟩)
  · exact (Segment.split (r:=B.y) h2).imp (fun h => ⟨h1,h,h3,h4⟩) (fun h => ⟨h1,h,h3,h4⟩)
  · exact (Segment.split (r:=B.z) h3).imp (fun h => ⟨h1,h2,h,h4⟩) (fun h => ⟨h1,h2,h,h4⟩)
  · exact (Segment.split (r:=B.u) h4).imp (fun h => ⟨h1,h2,h3,h⟩) (fun h => ⟨h1,h2,h3,h⟩)

def unit : Region := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩
def run {α : Type} (testAt : Region → α → Bool) (B : Region) : Channel.Grid α → Bool
  | .leaf a => testAt B a
  | .split d l r => run testAt (halve B d false) l && run testAt (halve B d true) r

lemma cover {α : Type} {testAt : Region → α → Bool} {B : Region} {P : Point}
    {G : Channel.Grid α} (ha : Law.on B P) (hc : run testAt B G=true) :
    ∃ (C : Region) (a : α), Law.on C P ∧ testAt C a=true := by
  induction G generalizing B with
  | leaf a => exact ⟨B,a,ha,hc⟩
  | split d l r hl hr =>
    rw [run,Bool.and_eq_true] at hc
    exact (split ha d).elim (fun u => hl u hc.1) (fun u => hr u hc.2)
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.FourDim
