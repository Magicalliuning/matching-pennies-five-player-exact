import EightFive

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open TriMatch EightFive EightEdge7
noncomputable section

variable {n k : ℕ} {S : Finset (Fin n)} {p : Die n → I} {t : Table n} {a : I} {w : ℝ}

theorem nine_floor (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    9≤(liveIn p S).card ∧ S.card+9≤2*(liveIn p S).card := by
  have he := nine_excess ho hn hs hw hg
  refine ⟨?_,he⟩
  have hf := witness_card_ge_five ho hn p t hs a hw hg
  by_cases h5 : S.card=5
  · exact (five_liveIn_ge_nine p t hs h5 a hw hg).2.2
  by_cases h7 : S.card=7
  · exact (seven_liveIn_ge_nine ho (by omega) p t hs h7 a hw hg).2
  obtain ⟨x,hx⟩ := ho
  omega

theorem at_nine (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) (hc : (liveIn p S).card=9) :
    DenseOn p S ∧
      ((S.card=5 ∧ ∃ A, S.powersetCard 2 \ (liveIn p S).image Subtype.val={A}) ∨
       S.card=7 ∨ (S.card=9 ∧ ∀ i∈S, (adjSet p S i).card=2)) := by
  obtain ⟨U,b,r,hU,_,hu,hl,hd,h⟩ := prune ho hn hs hw hg
  have h9 := (nine_floor ho hn (by omega) hw (hg.trans_le h)).1
  have eq : U=S := Finset.eq_of_subset_of_card_le hU (by omega)
  subst U
  refine ⟨hd,?_⟩
  by_cases h5 : S.card=5
  · left
    refine ⟨h5,Finset.card_eq_one.mp ?_⟩
    have hsub : (liveIn p S).image Subtype.val ⊆ S.powersetCard 2 := by
      intro A hA
      obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hd').2,d.property⟩
    rw [Finset.card_sdiff_of_subset hsub,Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_powersetCard,h5,hc]
    rfl
  right
  by_cases h7 : S.card=7
  · exact .inl h7
  have hh := nine_excess ho hn hs hw hg
  have hf := witness_card_ge_five ho hn p t hs a hw hg
  obtain ⟨x,hx⟩ := ho
  have hS : S.card=9 := by omega
  obtain ⟨V,_,_,hV,_,_,_,hV9,hdeg⟩ :=
    equality_nine_vertices ⟨x,hx⟩ hn hs hw hg (by omega)
  rw [Finset.eq_of_subset_of_card_le hV (by omega)] at hdeg
  exact .inr ⟨hS,hdeg⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
