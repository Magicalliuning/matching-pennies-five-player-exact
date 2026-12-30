import MaskFrame

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
open BinaryReduction BinaryReduction.Rigidity
open Bundles.Profile (Rows)
open Bundles.Masks (Layout nine ten works)
noncomputable section

def Survives (L : Layout) (R : Rows) :=
  Listed L R ∧ ∀ i j P, works L R i j P=false

def Pending (L : Layout) := ∃ R, Survives L R

variable {p : Bias} {r : Axis} {L : Layout} {t : Tab} {w : ℝ}

lemma possible (ht : Least p t (value 7) w) (hr : Isolated p r) (D : Frame p r L) :
    ∃ R, Matches D t R ∧ Survives L R := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [r.property];decide : 0<r.val.card)
  have h0 : Decodes t p r := by
    apply ht.leaf (i:=i)
    intro d hd hdi
    by_contra hn
    exact Finset.disjoint_left.mp (hr.2 d hd (Ne.symm hn)) hi hdi
  obtain ⟨R,hR,hm⟩ := extract ht D
  exact ⟨R,hm,hR,deny ht h0 hm⟩

/-- The two residual cases for an isolated pair use the same checker.
The omitted edge of the nine-edge graph is placed last. -/
theorem dichotomy (ht : Least p t (value 7) w) (hp : TenCore.Paired p t) :
    ((live p).card=10 ∧ Pending nine) ∨ ((live p).card=11 ∧ Pending ten) := by
  obtain ⟨r,hr,_,h⟩ := TenCore.paired_shapes hp
  rcases h with ⟨h10,d,hd⟩|⟨h11,he⟩
  · obtain ⟨D⟩ := frame_nine hr hd
    obtain ⟨R,_,hR⟩ := possible ht hr D
    exact .inl ⟨h10,R,hR⟩
  obtain ⟨D⟩ := frame_ten hr he
  obtain ⟨R,_,hR⟩ := possible ht hr D
  exact .inr ⟨h11,R,hR⟩

theorem minimal (ht : Least p t (value 7) w)
    (hn : ¬IsGreatest (groupPairsValues 2) (value 7)) :
    (10≤(live p).card ∧ Wire.short p=∅ ∧ SignedPair.terminal p t Finset.univ) ∨
      ((live p).card=10 ∧ Pending nine) ∨ ((live p).card=11 ∧ Pending ten) := by
  rcases TenCore.branch ht hn with hp|hd
  · exact .inr (dichotomy ht hp)
  exact .inl hd

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.DenseFive
