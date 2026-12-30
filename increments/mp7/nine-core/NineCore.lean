import SevenEdge5

/-! A short reduction for the least-support seven-player optimizer.
No classification of connected eight-edge graphs is required. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.NineCore
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
open SignedPair Information SevenEdge5 HallSparse
noncomputable section
variable {p : Bias} {t : Tab} {v w : ℝ} {d : Axis}

lemma split_live (h : Isolated p d) :
    live p = insert d (StrictPair.shared d p) ∧
    (live p).card = (StrictPair.shared d p).card + 1 := by
  have he : live p=insert d (StrictPair.shared d p) := by
    apply Finset.Subset.antisymm
    · intro e he
      by_cases hd : d=e
      · exact Finset.mem_insert.mpr (.inl hd.symm)
      refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩)
      exact fun _ hui => Finset.mem_compl.mpr (Finset.disjoint_right.mp (h.2 e he hd) hui)
    exact Finset.insert_subset h.1 Finset.inter_subset_right
  have hn : d∉StrictPair.shared d p :=
    fun h0 => StrictPair.excludes d (Finset.mem_inter.mp h0).1
  exact ⟨he,(congrArg Finset.card he).trans (Finset.card_insert_of_notMem hn)⟩

lemma isolated_pay (ht : Least p t (value 7) w) (h : Isolated p d) :
    ∃ a : I, value 7≤floorPay p t d.valᶜ 1 a := by
  obtain ⟨a,ha⟩ := StrictPair.of_isolated ht h
  refine ⟨a,?_⟩
  rw [floorPay,pow_one,pow_one]
  exact le_min (ht.balancedH.ge.trans (ha true)) (ht.balancedT.ge.trans (ha false))

def Paired (p : Bias) (t : Tab) : Prop :=
  ∃ d : Axis, Isolated p d ∧ short p=d.val ∧
    (live p).card=(StrictPair.shared d p).card+1 ∧
    8≤(StrictPair.shared d p).card ∧ (StrictPair.shared d p).card≤10 ∧
    ∃ a : I, headPoly p t ≤ floorPay p t d.valᶜ 1 a

def Branch (p : Bias) (t : Tab) :=
  Paired p t ∨ (10≤(live p).card ∧ short p=∅ ∧ SignedPair.terminal p t Finset.univ)

theorem branch (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7)) : Branch p t := by
  obtain ⟨r,hr,he⟩ := root_exists
  have hv := (seven_lower (exact_max hr he).1).lt_of_ne
    (fun h => hne (h ▸ exact_max hr he))
  have c := ht.core_cases hr he hv
  rcases (short p).eq_empty_or_nonempty with h|h
  · right
    refine ⟨c.large h,h,StrictPair.terminal (StrictPair.screen ht c.wide) ?_⟩
    intro d hd
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<d.val.card by rw [d.property];decide)
    have hu := StrictPair.low ht (StrictPair.of_isolated ht hd) hi
    rw [h] at hu
    exact Finset.notMem_empty i hu
  obtain ⟨d,hd,hs⟩ := Residual.leaf_pair ht c.wide h
  obtain ⟨a,ha⟩ := isolated_pay ht hd
  obtain ⟨_,_,h8,h10,_⟩ := seven_five_pair_window_eight ht hne a ha
  exact .inl ⟨d,hd,hs,(split_live hd).2,h8,h10,a,ht.balancedH.le.trans ha⟩

theorem nine (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7)) :
    HallFree p Finset.univ ∧ 9≤(live p).card := by
  refine ⟨(SixEdge.seven_counter_edges_ge_eight ht hne).1,?_⟩
  rcases branch ht hne with ⟨_,_,_,hc,h8,_⟩ | ⟨h10,_⟩ <;> omega

theorem equality (ht : Least p t (value 7) w)
    (hne : ¬IsGreatest (groupPairsValues 2) (value 7))
    (h9 : (live p).card=9) :
    ∃ (d e f : Axis), Isolated p d ∧ short p=d.val ∧
      e≠f ∧ internal d.valᶜ \ StrictPair.shared d p = {e,f} ∧
      (Disjoint e.val f.val ∨ (e.val ∩ f.val).card=1) ∧
      ∃ a : I, value 7≤floorPay p t d.valᶜ 1 a := by
  rcases branch ht hne with ⟨d,hd,hs,hc,_,_,a,ha⟩ | ⟨h10,_⟩
  · have hcard : (internal d.valᶜ \ StrictPair.shared d p).card=2 := by
      rw [Finset.card_sdiff_of_subset (show StrictPair.shared d p⊆internal d.valᶜ
        from Finset.inter_subset_left),StrictPair.ten_exact]
      omega
    obtain ⟨e,f,hef,heq⟩ := Finset.card_eq_two.mp hcard
    refine ⟨d,e,f,hd,hs,hef,heq,?_,a,ht.balancedH.ge.trans ha⟩
    by_cases h : Disjoint e.val f.val
    · exact .inl h
    obtain ⟨_,hei,hfi⟩ := Finset.not_disjoint_iff.mp h
    have h3 := common_three hef hei hfi
    have hu := Finset.card_union_add_card_inter e.val f.val
    rw [e.property,f.property,h3] at hu
    exact .inr (by omega)
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.NineCore
