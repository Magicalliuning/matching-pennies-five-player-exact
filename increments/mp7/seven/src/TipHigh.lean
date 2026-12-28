import TipCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
namespace Wire
variable {p : Bias} {t : Tab} {w x : ℝ} {i j k : Player}

lemma two_tips_at (hc : WideCuts p) (hs : SeparatedTips p) (h : ClosedTips p)
    (hi : i∈tips p) (hk : k∈tips p) (hne : i≠k) (hji : Link p j i) (hjk : Link p j k) :
    4 ≤ (ports p j).card := by
  have hn := sparse_tips hs _ hi _ hk hne
  have hd := hc i k hne hn
  have he (l : Player) (hl : l∈tips p) (ht : Link p j l) : fan p l ⊆ insert j (fan p j) := by
    intro a ha
    by_cases h0 : a=j
    · exact Finset.mem_insert.mpr (.inl h0)
    exact Finset.mem_insert.mpr (.inr (mem_fan.mpr
      (h l _ _ (tip_mem.mp hl) ht.flip (mem_fan.mp ha) (Ne.symm h0))))
  have hu : Disjoint ({i,k}:Team) (fan p i ∪ fan p k) := by
    apply Finset.disjoint_left.mpr
    intro a ha haf
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> rcases Finset.mem_union.mp haf with h1|h2
    · exact (mem_fan.mp h1).1 rfl
    · exact hn (mem_fan.mp h2).flip
    · exact hn (mem_fan.mp h1)
    · exact (mem_fan.mp h2).1 rfl
  have hp : ({i,k}:Team) ⊆ fan p j := by simp [Finset.insert_subset_iff,mem_fan,hji,hjk]
  have hq := (Finset.card_le_card (Finset.union_subset (hp.trans (Finset.subset_insert j _))
    (Finset.union_subset (he i hi hji) (he k hk hjk)))).trans (Finset.card_insert_le _ _)
  rw [Finset.card_union_of_disjoint hu,fan_card,
    show ({i,k}:Team).card=2 by simp [hne]] at hq
  omega

lemma three_need_high (hc : WideCuts p) (hs : SeparatedTips p) (h : ClosedTips p)
    (ht : (tips p).card=3) : ∃ j : Player, 4 ≤ (ports p j).card := by
  classical
  let f := fun i j => if Link p i j then 1 else (0:ℕ)
  have he (i : Player) : ∑ j : Player, f i j=(ports p i).card := by
    unfold f
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
    exact fan_card _ _
  have hh : ∑ j : Player, ∑ i ∈ tips p, f i j=6 := by
    rw [Finset.sum_comm]
    have h1 (i : Player) (hi : i∈tips p) : ∑ j, f i j=2 := (he i).trans (tip_mem.mp hi)
    rw [Finset.sum_congr rfl h1,Finset.sum_const,ht];rfl
  by_contra! hx
  have hbound (j : Player) : ∑ i ∈ tips p, f i j ≤ if j∈tips p then 0 else 1 := by
    unfold f
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    let S := (tips p).filter (fun i => Link p i j)
    by_cases hj : j∈tips p
    · rw [if_pos hj]
      have ht' : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
        exact sparse_tips hs _ hi _ hj hij.1 hij
      exact le_of_eq (congrArg Finset.card ht')
    rw [if_neg hj]
    by_contra! hn
    obtain ⟨i,hi,k,hk,hik⟩ := Finset.one_lt_card.mp hn
    obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
    obtain ⟨hk,hkj⟩ := Finset.mem_filter.mp hk
    exact (hx j).not_ge (two_tips_at hc hs h hi hk hik hij.flip hkj.flip)
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hbound j)
  have hr : (∑ j : Player, if j∈tips p then (0:ℕ) else 1)=4 := by
    have he' (j : Player) :
        (if j∈tips p then (0:ℕ) else 1) = if j∈(tips p)ᶜ then 1 else 0 := by
      by_cases hu : j∈tips p <;> simp [hu]
    simp only [he']
    rw [←Finset.sum_filter,show Finset.univ.filter (fun j => j∈(tips p)ᶜ)=(tips p)ᶜ by
      ext j;simp,Finset.sum_const,Finset.card_compl,ht];rfl
  linarith only [hh,hb,hr]

theorem many_edges (ht : Least p t (value 7) w) (hc : WideCuts p) (hs : SeparatedTips p)
    (h : ClosedTips p) (hd : short p=∅) : 10 ≤ (live p).card := by
  have h0 := tips_count ht hs
  have he : (∑ _i : Player, (3:ℕ))=21 := by rw [Finset.sum_const];rfl
  by_contra! hh
  have hr := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => slack_min ht i)
  rw [he,slack_sum,hd,Finset.card_empty] at hr
  have hx : (tips p).card=3 := by omega
  obtain ⟨j,hj⟩ := three_need_high hc hs h hx
  have hu := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => slack_min ht i)
    ⟨j,Finset.mem_univ j,show 3<slack p j by unfold slack;omega⟩
  rw [he,slack_sum,hd,Finset.card_empty] at hu
  omega

end Wire

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
