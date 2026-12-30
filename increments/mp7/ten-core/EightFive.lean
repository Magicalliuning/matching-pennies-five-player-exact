import RouteBoth
import FiveBridge
import SevenLimit

namespace OMA.S_matching_pennies_pairwise_shared_dice.EightFive
open BinaryReduction BinaryReduction.Rigidity HallSparse SignedPair Information
open LeafPeel SevenEdge5
open Bundles.Profile (reduce_eight eight_inputs)

noncomputable section
variable {n k : ℕ} {p : Die n → I} {S : Finset (Fin n)} {w : ℝ}

/-- Any internal graph on five survivors with at most eight live edges.
The ambient size, the number of extra pairs, exterior inputs and the
private randomization of every row are unrestricted. -/
theorem five_sparse (p : Die n → I) (t : Table n) (hS : S.card=5)
    (hc : (liveIn p S).card≤8) (a : I) (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k * col p t S true) ((1-(a:ℝ))^k * col p t S false) ≤ w :=
  reduce_eight eight_inputs hS hc t a hw

theorem five_liveIn_ge_nine (p : Die n → I) (t : Table n)
    (hs : n=S.card+2*k) (hS : S.card=5) (a : I)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    HallFree p S ∧ (∀ i∈S, 2≤(adjSet p S i).card) ∧ 9≤(liveIn p S).card := by
  have ho : Odd n := ⟨k+2,by omega⟩
  obtain ⟨hh,hm,_⟩ := five_liveIn_ge_eight ho (by omega) p t hs hS a hw hg
  refine ⟨hh,hm,?_⟩
  by_contra! he
  rw [show (n-3)/2=k+1 by omega] at hw
  exact (five_sparse p t hS (by omega) a hw).not_gt hg

theorem five_binary {p : Die 5 → I} {t : Table 5} (hc : (live p).card≤8)
    (a : I) (hw : IsGreatest (groupPairsValues (k+1)) w) :
    min ((a:ℝ)^k*headPoly p t) ((1-(a:ℝ))^k*tailPoly p t) ≤ w := by
  have he : (liveIn p Finset.univ).card≤8 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hc
  exact five_sparse p t (S:=Finset.univ) (by simp) he a hw

/-- At nine internal edges no leaf can remain on seven survivors. This
does not use a least-support hypothesis. -/
theorem seven_at_nine (p : Die n → I) (t : Table n)
    (hs : n=S.card+2*k) (hS : S.card=7) (a : I)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (he : (liveIn p S).card≤9) :
    (liveIn p S).card=9 ∧ ∀ i∈S, 2≤(adjSet p S i).card := by
  have ho : Odd n := ⟨k+3,by omega⟩
  obtain ⟨hh,h9⟩ := EightEdge7.seven_liveIn_ge_nine ho (by omega) p t hs hS a hw hg
  refine ⟨le_antisymm he h9,?_⟩
  intro x hx
  by_contra! h
  have hp := hh.deg_pos hx
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (by omega : (adjSet p S x).card=1)
  have hm : y∈adjSet p S x := by rw [hy];simp
  obtain ⟨hyS,hxy⟩ := mem_adjSet.mp hm
  obtain ⟨b,hb⟩ := leaf_peel (k:=k) p t hx hyS hxy.ne hy a
  obtain ⟨hc,hl⟩ := OddKernel.prune_card hx hyS hxy
  have hu := (five_liveIn_ge_nine (k:=k+1) (S:=S \ {x,y}) p t (by omega)
    (by omega) b hw (hg.trans_le hb)).2.2
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.EightFive
