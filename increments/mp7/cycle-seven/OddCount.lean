import OddKernel
import EightSeven
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open TriMatch LeafPeel SevenEdge5 EightEdge7
noncomputable section
variable {n k : ℕ} {S U : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a : I} {w : ℝ}

lemma dense_edges (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hd : DenseOn p S) :
    S.card+9≤2*(liveIn p S).card ∧
      (2*(liveIn p S).card=S.card+9 →
        (S.card=7 ∧ (liveIn p S).card=8) ∨
        (S.card=9 ∧ ∀ i∈S, (adjSet p S i).card=2)) := by
  rcases five_or_large ho hn hs hw hg hd with ⟨h5,he⟩|⟨h7,he⟩
  · exact ⟨by omega,by omega⟩
  by_cases hs7 : S.card=7
  · have h8 := (seven_liveIn_ge_eight ho (by omega) p t hs hs7 a hw hg).2
    exact ⟨by omega,fun h => .inl ⟨hs7,by omega⟩⟩
  have h9 : 9≤S.card := by obtain ⟨_,_⟩ := ho;omega
  refine ⟨by omega,fun h => .inr ⟨by omega,fun i hi => ?_⟩⟩
  by_contra hx
  have he' : 2 < (adjSet p S i).card := lt_of_le_of_ne (hd i hi) (Ne.symm hx)
  have hlt := Finset.sum_lt_sum hd ⟨i,hi,he'⟩
  rw [sum_deg_eq_two_edges,Finset.sum_const,smul_eq_mul] at hlt
  omega

theorem nine_excess (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    S.card+9≤2*(liveIn p S).card := by
  obtain ⟨U,b,r,_,_,hc,he,hd,h⟩ := prune ho hn hs hw hg
  have hu := (dense_edges ho hn (by omega) hw (hg.trans_le h) hd).1
  omega

theorem equality_set (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hE : 2*(liveIn p S).card=S.card+9) :
    ∃ (U : Finset (Fin n)) (b : I) (r : ℕ), U⊆S ∧ U.card+2*r=S.card ∧
      (liveIn p U).card+r=(liveIn p S).card ∧ DenseOn p U ∧
      floorPay p t S k a ≤ floorPay p t U (k+r) b ∧
      ((U.card=7 ∧ (liveIn p U).card=8) ∨
        (U.card=9 ∧ ∀ i∈U, (adjSet p U i).card=2)) := by
  obtain ⟨U,b,r,hU,_,hc,he,hd,h⟩ := prune ho hn hs hw hg
  obtain ⟨h1,h2⟩ := dense_edges ho hn (by omega) hw (hg.trans_le h) hd
  exact ⟨U,b,r,hU,hc,by omega,hd,h,h2 (by omega)⟩

theorem global_edges (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<min (headPoly p t) (tailPoly p t)) :
    (n-3)/2+6 ≤ (live p).card := by
  have h : w<floorPay p t Finset.univ 0 0 := by
    simpa [floorPay,col,unanimous,headPoly,tailPoly,avg,face] using hg
  have he := nine_excess (a:=(0:I)) ho hn (by simp) hw h
  have hx : liveIn p Finset.univ=live p := by ext; simp [liveIn]
  rw [hx,Finset.card_univ,Fintype.card_fin] at he
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
