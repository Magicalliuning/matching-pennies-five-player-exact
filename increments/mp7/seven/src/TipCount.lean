import SafeCut
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
namespace Wire
variable {p : Bias} {t : Tab} {w x : ℝ} {i j k : Player} {S : Team}

def short (p : Bias) := Finset.univ.filter (fun i : Player => (ports p i).card < 2)
def tips (p : Bias) := Finset.univ.filter (fun i : Player => (ports p i).card=2)

lemma short_mem : i∈short p ↔ (ports p i).card<2 := by simp [short]
lemma tip_mem : i∈tips p ↔ (ports p i).card=2 := by simp [tips]

lemma fan_card (p : Bias) (i : Player) : (fan p i).card=(ports p i).card := by
  refine Finset.card_bij (fun j _ => spoke i j) ?_ ?_ ?_
  · exact fun _ hj => (mem_fan.mp hj).ports
  · intro j hj k hk he
    exact spoke_unique (by simp [nbrs,(mem_fan.mp hj).1.symm])
      (by simp [nbrs,(mem_fan.mp hk).1.symm]) he
  · intro d hd
    obtain ⟨j,hj,he⟩ := spoke_eq hd
    exact ⟨j,mem_fan.mpr hj,he⟩

lemma single_short (h : WideCuts p) (hi : i ∈ short p) (hj : j ∈ short p)
    (hne : i≠j) : Link p i j := by
  by_contra hn
  have hu := (h i j hne hn).trans (Finset.card_union_le _ _)
  rw [fan_card,fan_card] at hu
  rw [short_mem] at hi hj
  omega

lemma short_count (h : WideCuts p) : (short p).card ≤ 2 := by
  rcases (short p).eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have hh : short p ⊆ insert i (fan p i) := by
    intro j hj
    by_cases he : i=j
    · exact Finset.mem_insert.mpr (.inl he.symm)
    exact Finset.mem_insert.mpr (.inr (mem_fan.mpr (single_short h hi hj he)))
  have hu := (Finset.card_le_card hh).trans (Finset.card_insert_le _ _)
  rw [fan_card] at hu
  rw [short_mem] at hi
  omega

lemma sparse_tips (h : SeparatedTips p) : Apart p (tips p) := by
  intro i hi j hj _ he
  have hh := h i j he (tip_mem.mp hi)
  rw [tip_mem.mp hj] at hh
  omega

lemma tips_count (ht : Least p t (value 7) w) (h : SeparatedTips p) :
    (tips p).card ≤ 3 := apart_small ht (sparse_tips h)

lemma short_bound (ht : Least p t (value 7) w) (h : SeparatedTips p)
    (hh : (short p).Nonempty) : (tips p).card ≤ 2 := by
  obtain ⟨i,hi⟩ := hh
  have h0 : i∉tips p := fun hg => (short_mem.mp hi).ne (tip_mem.mp hg)
  have he (j : Player) (hj : j ∈ tips p) : ¬Link p i j := by
    intro hu
    have hm := h j i hu.flip (tip_mem.mp hj)
    rw [short_mem] at hi
    omega
  have hs : Apart p (insert i (tips p)) := by
    intro j hj k hk hjk hf
    rcases Finset.mem_insert.mp hj with e|hj'
    · subst j
      exact he k ((Finset.mem_insert.mp hk).resolve_left hjk.symm) hf
    rcases Finset.mem_insert.mp hk with e|hk'
    · subst k;exact he j hj' hf.flip
    exact sparse_tips h _ hj' _ hk' hjk hf
  have ht' := apart_small ht hs
  rw [Finset.card_insert_of_notMem h0] at ht'
  omega

lemma count_ports (p : Bias) :
    ∑ i : Player, (ports p i).card = 2*(live p).card := by
  have hv (i : Player) : (ports p i).card = ∑ d ∈ live p, if i∈d.val then 1 else 0 := by
    rw [←Finset.sum_filter];simp [ports]
  simp only [hv]
  rw [Finset.sum_comm]
  have hw (d : Axis) : (∑ i : Player, if i∈d.val then 1 else 0)=(2:ℕ) := by
    rw [←Finset.sum_filter]
    simp [d.property]
  simp only [hw,Finset.sum_const,smul_eq_mul,mul_comm]

def slack (p : Bias) (i : Player) :=
  (ports p i).card + (if i∈short p then 2 else 0) + (if i∈tips p then 1 else 0)

lemma slack_min (ht : Least p t (value 7) w) (i : Player) : 3 ≤ slack p i := by
  have h0 : 0 < (ports p i).card := by
    obtain ⟨j,hj⟩ := neighbor ht i
    exact Finset.card_pos.mpr ⟨_,hj.ports⟩
  simp only [slack,short_mem,tip_mem]
  split_ifs <;> omega

lemma slack_sum (p : Bias) :
    ∑ i, slack p i=2*(live p).card+2*(short p).card+(tips p).card := by
  simp only [slack,Finset.sum_add_distrib,count_ports]
  rw [←Finset.sum_filter,←Finset.sum_filter]
  simp [mul_comm]

theorem edge_floor (ht : Least p t (value 7) w) (h : SeparatedTips p) (hc : WideCuts p) :
    8 ≤ (live p).card ∧ (short p=∅ → 9 ≤ (live p).card) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => slack_min ht i)
  rw [slack_sum] at hh
  have h0 : (∑ _i : Player, (3:ℕ))=21 := by rw [Finset.sum_const];rfl
  rw [h0] at hh
  have hs := short_count hc
  have hd := tips_count ht h
  rcases (short p).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty] at hh;omega
  have hb := short_bound ht h he
  exact ⟨by omega,fun hh => (he.ne_empty hh).elim⟩

end Wire

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
