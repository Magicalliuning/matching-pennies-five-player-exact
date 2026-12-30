import TipDensity
import OddMinimal

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
noncomputable section
variable {n k : ℕ} {p : Die n → I} {S U : Finset (Fin n)}
  {t : Table n} {w : ℝ} {a : I}

/-- Every deleted player in a graph of positive minimum degree needs a
deleted incident edge. The count is on the original internal graph. -/
lemma loss (h : HallFree p S) (hu : U⊆S) :
    S.card-U.card ≤ 2*((liveIn p S).card-(liveIn p U).card) := by
  let L := liveIn p S \ liveIn p U
  have he : liveIn p U⊆liveIn p S := by
    intro d hd
    obtain ⟨hd,hb⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd,hb.trans hu⟩
  have hsub : S \ U ⊆ L.biUnion (fun d => d.val) := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (h.deg_pos hi)
    obtain ⟨hj,d,hd,hd1,hd2,hne⟩ := mem_adjSet.mp hj
    have hx : d.val ⊆ S := by
      rw [die_pair_eq hd1 hd2 hne]
      exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    refine Finset.mem_biUnion.mpr ⟨d,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨hd,hx⟩,fun hh => hn ((Finset.mem_filter.mp hh).2 hd1)⟩,hd1⟩
  have hh := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ d∈L, d.val.card = L.card*2 := by
    rw [Finset.sum_congr rfl (show ∀ d∈L,d.val.card=2 from fun d _ => d.property),
      Finset.sum_const,smul_eq_mul]
  rw [Finset.card_sdiff_of_subset hu,h2,show L.card=(liveIn p S).card-(liveIn p U).card
    from Finset.card_sdiff_of_subset he] at hh
  omega

def Straight (p : Die n → I) (S : Finset (Fin n)) :=
  ∀ i∈S, ∀ j∈S, Adj p i j → (adjSet p S i).card=2 → (adjSet p S j).card=2 →
    ∃ x∈S, adjSet p S i={x,j} ∧ adjSet p S j={x,i}

theorem lower_if_bent (t : Table n) (a : I) (k : ℕ) (hd : DenseOn p S)
    (h : ¬Straight p S) :
    ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)), U.card=S.card ∧
      (liveIn q U).card < (liveIn p S).card ∧ floorPay p t S k a ≤ floorPay q u U k a := by
  unfold Straight at h
  push Not at h
  obtain ⟨i,hi,j,hj,hij,di,dj,h⟩ := h
  obtain ⟨x,hx,hxj,hxi,h1⟩ := companion hi hj hij di
  obtain ⟨y,hy,hyi,hyj,h2⟩ := companion hj hi hij.symm dj
  have hxy : x≠y := by rintro rfl;exact h _ hx h1 h2
  obtain ⟨q,u,U,hc,hl,hH,hT⟩ := shorten t hd hi hj hij hx hy hxi hyj h1 h2 hxj hyi hxy
  exact ⟨q,u,U,hc,hl,min_le_min (mul_le_mul_of_nonneg_left hH (pow_nonneg a.property.1 k))
      (mul_le_mul_of_nonneg_left hT (pow_nonneg (sub_nonneg.mpr a.property.2) k))⟩

theorem streamline {k : ℕ} {p : Die n → I} {t : Table n} {S : Finset (Fin n)} {a : I}
    (ho : Odd n) (hn : 5≤n) (hs : n=S.card+2*k)
    (hw : IsGreatest (groupPairsValues ((n-3)/2)) w)
    (hg : w<floorPay p t S k a) :
    ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)) (r : ℕ) (b : I),
      U.card+2*r=S.card ∧ (liveIn q U).card+r≤(liveIn p S).card ∧
      floorPay p t S k a ≤ floorPay q u U (k+r) b ∧
      IrreduciblePay q u U (k+r) b ∧ NeighboursHigh q U ∧ Straight q U := by
  have hh := hall ho hn hs hw hg
  by_cases hm : IrreduciblePay p t S k a
  · have hd : DenseOn p S := fun _ => min_degree (expansion hm hh)
    by_cases ht : NeighboursHigh p S ∧ Straight p S
    · exact ⟨p,t,S,0,a,by omega,by omega,le_rfl,hm,ht⟩
    have hstep : ∃ (q : Die n → I) (u : Table n) (U : Finset (Fin n)), U.card=S.card ∧
        (liveIn q U).card < (liveIn p S).card ∧ floorPay p t S k a ≤ floorPay q u U k a := by
      rcases not_and_or.mp ht with h|h
      · exact lower_if_not_high ho hn hs hw hg hd h
      exact lower_if_bent t a k hd h
    obtain ⟨q,u,U,hc,hl,he⟩ := hstep
    obtain ⟨q',u',U',r,b,hd',hl',he',hs'⟩ := streamline ho hn (by omega) hw (hg.trans_le he)
    exact ⟨q',u',U',r,b,by omega,by omega,he.trans he',hs'⟩
  unfold IrreduciblePay at hm
  push Not at hm
  obtain ⟨U,hU,r,hr,hc,b,hb⟩ := hm
  have hl := loss hh hU
  obtain ⟨q,u,V,l,c,hc',hl',hg',he⟩ := streamline ho hn (by omega) hw (hg.trans_le hb)
  exact ⟨q,u,V,r+l,c,by omega,by omega,by rw [←Nat.add_assoc];exact hb.trans hg',
    by rw [←Nat.add_assoc];exact he⟩
termination_by (liveIn p S).card
decreasing_by all_goals omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
