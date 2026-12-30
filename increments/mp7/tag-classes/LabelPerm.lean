import LabelBlock

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Layout Idx nine ten Can)
open Bundles.Profile (Rows book turn)
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {r : Axis} {L : Layout}

structure Sym where
  perm : Fin 5 → Fin 5
  reindex : Idx → Idx

def Valid (L : Layout) (a : Sym) :=
  (∀ i j,a.perm i=a.perm j → i=j) ∧
  (∀ i j,a.reindex i=a.reindex j → i=j) ∧
  (∀ j,L.live j=L.live (a.reindex j)) ∧
  (∀ j,(wire (a.reindex j)).val=(wire j).val.image a.perm)

def identity : Sym := ⟨id,id⟩

theorem identity_valid (L : Layout) : Valid L identity :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ => rfl,fun j => by simp [identity]⟩

lemma Frame.incidence (D : Frame p r L) (i : Fin 5) (j : Idx) :
    D.v i ∈ (D.e j).val ↔ i ∈ (wire j).val := by
  rw [D.ends]
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    rwa [← D.vInj he]
  exact fun h => Finset.mem_image_of_mem _ h

lemma relabel_incidence {a : Sym} (ha : Valid L a) (i : Fin 5) (j : Idx) :
    a.perm i ∈ (wire (a.reindex j)).val ↔ i ∈ (wire j).val := by
  rw [ha.2.2.2]
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    rwa [←ha.1 k i he]
  exact fun h => Finset.mem_image_of_mem _ h

def Frame.change (D : Frame p r L) (hl : localSpec L) (a : Sym) (ha : Valid L a) :
    Frame p r L where
  e := D.e ∘ a.reindex
  v := D.v ∘ a.perm
  vInj := D.vInj.comp (fun _ _ => ha.1 _ _)
  ends j := by
    rw [Function.comp_apply,D.ends,ha.2.2.2,Finset.image_image]
  inj := D.inj.comp (fun _ _ => ha.2.1 _ _)
  outside j := D.outside _
  liveAt j hj := D.liveAt _ ((ha.2.2.1 j).symm.trans hj)
  degree := D.degree
  distinct := D.distinct
  covers i j := by
    obtain ⟨hs,hj⟩ := hl.2.2.1 i j
    exact ⟨hs,(D.incidence _ _).mpr ((relabel_incidence ha i _).mpr hj)⟩
  all i d hd hi := by
    obtain ⟨k,hk⟩ := D.all (a.perm i) d hd hi
    have hsur : Function.Surjective a.reindex :=
      Finite.surjective_of_injective (fun _ _ => ha.2.1 _ _)
    obtain ⟨j,hj⟩ := hsur (L.pos (a.perm i) k)
    have h0 : L.live j=true := by rw [ha.2.2.1,hj];exact (D.covers _ k).1
    have h1 : i∈(wire j).val := (relabel_incidence ha i j).mp ((D.incidence _ _).mp (by
      rw [hj,hk]
      exact hi))
    obtain ⟨m,hm⟩ := hl.2.2.2 i j h0 h1
    exact ⟨m,by rw [Function.comp_apply,hm,hj,hk]⟩

abbrev Tags := Idx → ℕ

def num (a : Tags) : ℕ :=
  a 0 + 3*(a 1 + 3*(a 2 + 3*(a 3 + 3*(a 4 + 3*(a 5 +
    3*(a 6 + 3*(a 7 + 3*(a 8 + 3*a 9))))))))

def paint (D : Frame p r L) (t : Tab) (c : Bool) : Tags :=
  fun i => if L.live i then tag p t c (D.e i) else 0

def reverse (a : ℕ) := if a=1 then 2 else if a=2 then 1 else a

def image (a : Sym) (b : Bool) (z : Tags) : Tags :=
  fun i => if b then reverse (z (a.reindex i)) else z (a.reindex i)

lemma reverse_tag (p : Bias) (t : Tab) (e : Axis) (c : Bool) :
    tag p t (!c) e=reverse (tag p t c e) := by
  classical
  rw [tag_value,tag_value]
  by_cases h1 : Forces t p e true <;> by_cases h2 : Forces t p e false <;>
    cases c <;> simp [turn,h1,h2,reverse]

lemma image_paint (D : Frame p r L) (hs : localSpec L) (a : Sym) (ha : Valid L a)
    (t : Tab) (c b : Bool) :
    paint (D.change hs a ha) t (turn b c)=image a b (paint D t c) := by
  funext i
  simp only [paint,image,←ha.2.2.1 i]
  cases b <;> cases h : L.live i <;> simp [Frame.change,turn,reverse_tag]
  all_goals rfl

def Canonical (L : Layout) (z : Tags) := ∀ a, Valid L a → ∀ b, num z≤num (image a b z)

lemma choose_orientation (D : Frame p r L) (hs : localSpec L) (t : Tab) :
    ∃ (U : Frame p r L) (c : Bool), Canonical L (paint U t c) := by
  classical
  let good (k : ℕ) := ∃ (U : Frame p r L) (c : Bool), num (paint U t c)=k
  have ex : ∃ k, good k := ⟨_,D,false,rfl⟩
  obtain ⟨U,c,hc⟩ := Nat.find_spec ex
  refine ⟨U,c,?_⟩
  intro a ha b
  rw [hc,←image_paint U hs a ha]
  exact Nat.find_min' ex ⟨_,_,rfl⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
