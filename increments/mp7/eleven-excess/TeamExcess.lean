import TeamNine

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section
variable {n k : ℕ} {p : Die n → I} {S : Finset (Fin n)}
  {t : Table n} {w : ℝ} {a : I}

/-- Every strict improvement, with any number of detached pairs and
arbitrary binary rows, has at least eleven more internal edge ends than survivors. -/
theorem eleven_excess (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    9≤(liveIn p S).card ∧ S.card+11≤2*(liveIn p S).card := by
  obtain ⟨h9,h0⟩ := nine_floor ho hn hs hw hg
  refine ⟨h9,?_⟩
  by_contra! h
  have he : 2*(liveIn p S).card=S.card+9 := by obtain ⟨x,hx⟩ := ho;omega
  obtain ⟨U,b,r,_,hc,hl,hm,hU,hd⟩ := equality_nine_vertices ho hn hs hw hg he
  exact degree_two_nine_impossible ho hn (by omega) hw (hg.trans_le hm) hU (by omega) hd

theorem full_eleven (ho : Odd n) (hn : 5≤n)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<min (headPoly p t) (tailPoly p t)) :
    9≤(live p).card ∧ (n-3)/2+7 ≤ (live p).card := by
  have h : w<floorPay p t Finset.univ 0 0 := by
    simpa [floorPay,col,unanimous,headPoly,tailPoly,avg,face] using hg
  have he := eleven_excess (a:=(0:I)) ho hn (by simp) hw h
  have hx : liveIn p Finset.univ=live p := by ext; simp [liveIn]
  rw [hx,Finset.card_univ,Fintype.card_fin] at he
  omega

theorem new_equality (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (he : 2*(liveIn p S).card=S.card+11) :
    ∃ (U : Finset (Fin n)) (b : I) (r : ℕ), U⊆S ∧ U.card+2*r=S.card ∧
      (liveIn p U).card+r=(liveIn p S).card ∧ DenseOn p U ∧
      floorPay p t S k a ≤ floorPay p t U (k+r) b ∧
      ((U.card=7 ∧ (liveIn p U).card=9) ∨ (U.card=9 ∧ (liveIn p U).card=10) ∨
        (U.card=11 ∧ (liveIn p U).card=11)) := by
  obtain ⟨U,b,r,hU,_,hc,hl,hd,hm⟩ := prune ho hn hs hw hg
  obtain ⟨h9,h11⟩ := eleven_excess ho hn (by omega) hw (hg.trans_le hm)
  have hb := count hd
  refine ⟨U,b,r,hU,hc,by omega,hd,hm,?_⟩
  omega

/-- Nine edges allow only five or seven survivors. -/
theorem nine_shapes (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (he : (liveIn p S).card=9) :
    DenseOn p S ∧ (S.card=5 ∨ S.card=7) := by
  have h := (eleven_excess ho hn hs hw hg).2
  obtain ⟨hd,h5|h7|h9⟩ := at_nine ho hn hs hw hg he
  · exact ⟨hd,.inl h5.1⟩
  · exact ⟨hd,.inr h7⟩
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
