import NineTags
import TenTags

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Masks (Layout Can nine ten)
noncomputable section

def Critical (p : Bias) (t : Tab) (L : Layout) (l : List ℕ) :=
  ∃ r : Axis, Isolated p r ∧ ∃ D : Frame p r L, ∃ b : Bool, ∃ k∈l,
    paint D t b=decode k ∧
      ∃ R∈candidates L k, Signed D t b R ∧ Listed L R ∧ ¬Can L R

theorem from_list {L : Layout} (hs : localSpec L) {l : List ℕ}
    (hc : Covers L l.contains 0 (limit L))
    {p : Bias} {r : Axis} {t : Tab} {w : ℝ}
    (ht : Least p t (value 7) w) (hr : Isolated p r)
    (D : Frame p r L) : Critical p t L l := by
  obtain ⟨U,b,h⟩ := chosen ht hr D hs
  obtain ⟨k,hk,he,_⟩ := restricted hc h
  obtain ⟨R,hR,hcolor,hm⟩ := signed_extract ht U b
  have hcfg : Config L (paint U t b) R := by
    intro i
    have he' : Bundles.Profile.localLabels (L.d i) (R i) =
        fun j => paint U t b (L.pos i j) := by
      funext j
      rw [paint,if_pos (U.covers i j).1]
      exact hcolor i j
    have hh := (Bundles.Profile.in_bucket (Or.inr (U.degree i)) (hR i)).2
    rw [he'] at hh
    exact hh
  have hd : Decodes t p r := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
    apply ht.leaf (i:=i)
    intro d hd hdi
    by_contra hn
    exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi
  rw [he] at hcfg
  exact ⟨r,hr,U,b,k,List.contains_iff_mem.mp hk,he,R,complete hcfg,hm,
    ⟨hR,fun j => tag p t b (U.e j),hcolor⟩,signed_cannot ht hd hm⟩

def Filtered (p : Bias) (t : Tab) :=
  (Wire.short p=∅ ∧ SignedPair.terminal p t Finset.univ) ∨
    (live p).card=10 ∧ Critical p t nine nineTags ∨
    (live p).card=11 ∧ Critical p t ten tenTags

theorem filtered {p : Bias} {t : Tab} {w : ℝ} (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) : Filtered p t := by
  rcases TenCore.branch ht hn with hp|hd
  · right
    obtain ⟨r,hr,_,h⟩ := TenCore.paired_shapes hp
    rcases h with ⟨h10,d,hh⟩|⟨h11,hh⟩
    · obtain ⟨D⟩ := frame_nine hr hh
      exact .inl ⟨h10,from_list nine_spec nine_cover ht hr D⟩
    obtain ⟨D⟩ := frame_ten hr hh
    exact .inr ⟨h11,from_list ten_spec ten_cover ht hr D⟩
  exact .inl hd.2

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
