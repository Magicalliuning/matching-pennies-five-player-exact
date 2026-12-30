import EightResult
import OddCount

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity Information SignedPair HallSparse EightEdge7
noncomputable section
variable {n k : ℕ} {p : Die n → I} {t : Table n} {S : Finset (Fin n)} {w : ℝ} {a : I}

theorem equality_nine_vertices (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hE : 2*(liveIn p S).card=S.card+9) :
    ∃ (U : Finset (Fin n)) (b : I) (r : ℕ), U⊆S ∧ U.card+2*r=S.card ∧
      (liveIn p U).card+r=(liveIn p S).card ∧
      floorPay p t S k a ≤ floorPay p t U (k+r) b ∧
      U.card=9 ∧ ∀ i∈U, (adjSet p U i).card=2 := by
  obtain ⟨U,b,r,hU,hc,he,_,h,h7|h9⟩ := equality_set ho hn hs hw hg hE
  · have h9 := (seven_liveIn_ge_nine ho (by omega) p t (by omega) h7.1 b hw (hg.trans_le h)).2
    omega
  exact ⟨U,b,r,hU,hc,he,h,h9⟩

theorem sparse_seven {p : Die 7 → I} {t : Table 7}
    (hc : (live p).card≤8) {w : ℝ} (hw : IsGreatest (groupPairsValues 2) w) :
    min (headPoly p t) (tailPoly p t)≤w := by
  by_contra! h
  have hh : w<floorPay p t Finset.univ 0 0 := by
    simpa [floorPay,col,unanimous,headPoly,tailPoly,avg,face] using h
  have he := (seven_liveIn_ge_nine (S:=Finset.univ) (k:=0) (by decide) (by decide) p t
    (by simp) (by simp) 0 hw hh).2
  have hu : liveIn p Finset.univ=live p := by ext;simp [liveIn]
  rw [hu] at he
  omega
end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
