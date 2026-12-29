import SquareResult
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {i j : Player}

def vertices (p : Bias) := Finset.univ.filter (fun i => (fan p i).Nonempty)
def mark (p : Bias) (i : Player) := if i∈vertices p then (1:ℕ) else 0

lemma mem_vertices : i∈vertices p ↔ (fan p i).Nonempty := by simp [vertices]
lemma total_marks (p : Bias) : (∑ i, mark p i)=(vertices p).card := by
  unfold mark
  rw [←Finset.sum_filter]
  simp

lemma live_at (h : Link p i j) : i∈vertices p :=
  mem_vertices.mpr ⟨j,mem_fan.mpr h⟩

lemma local_walk (h : Thin p) (i : Player) :
    (∑ j∈fan p i, (fan p j).card)+(if (fan p i).card=3 then 1 else 0)+mark p i
      ≤ (fan p i).card+mark p i*(vertices p).card := by
  by_cases hi : i∈vertices p
  case neg =>
    have he : fan p i=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hx => hi (mem_vertices.mpr hx))
    simp [he,mark,hi]
  rw [show mark p i=1 by simp [mark,hi],one_mul,two_walk]
  let g (j : Player) := (fan p i∩fan p j).card
  let f (j : Player) := if j=i then (fan p i).card else mark p j
  have h0 (j : Player) (_ : j∈Finset.univ) : g j≤f j := by
    by_cases ej : j=i
    · simp [g,f,ej]
    by_cases hj : j∈vertices p
    · exact (h i j (Ne.symm ej)).trans_eq (by simp [f,ej,mark,hj])
    have he : fan p j=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hx => hj (mem_vertices.mpr hx))
    simp [g,he]
  have hf : (∑ j, f j)+1=(fan p i).card+(vertices p).card := by
    rw [←total_marks,←Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ←Finset.add_sum_erase Finset.univ (mark p) (Finset.mem_univ i)]
    have hh : (∑ j∈Finset.univ.erase i,f j)=∑ j∈Finset.univ.erase i,mark p j := by
      exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [hh,show f i=(fan p i).card by simp [f],show mark p i=1 by simp [mark,hi]]
    omega
  rw [←hf]
  apply Nat.add_le_add_right
  split
  · rename_i he
    have hm : ∃ j∈Finset.univ, g j<f j := by
      by_contra! hn
      obtain ⟨n,hp⟩ := induced_even p (fan p i)
      have hu (j) (hj : j∈fan p i) : (fan p i∩fan p j).card=1 := by
        have hne := (mem_fan.mp hj).1.symm
        have hr := live_at (mem_fan.mp hj).flip
        exact (le_antisymm (h0 j (Finset.mem_univ j)) (hn j (Finset.mem_univ j))).trans
          (by simp [f,hne,mark,hr])
      rw [Finset.sum_congr rfl hu,Finset.sum_const,smul_eq_mul,mul_one,he] at hp
      omega
    exact Nat.succ_le_of_lt (Finset.sum_lt_sum h0 hm)
  rw [add_zero]
  exact Finset.sum_le_sum h0

theorem support_count (h : Thin p) :
    10*(live p).card≤(vertices p).card*(vertices p).card+7*(vertices p).card := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => local_walk h i)
  have h0 (i : Player) : 6*(fan p i).card ≤
      (fan p i).card^2+(if (fan p i).card=3 then 1 else 0)+8*mark p i := by
    by_cases hi : i∈vertices p
    · rw [show mark p i=1 by simp [mark,hi]]
      generalize (fan p i).card=d
      split
      · subst d;decide
      rename_i hd
      rcases lt_or_gt_of_ne hd with hu|hu <;> nlinarith
    have hh := Finset.not_nonempty_iff_eq_empty.mp (fun hx => hi (mem_vertices.mpr hx))
    simp [hh]
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h0 i)
  simp only [Finset.sum_add_distrib,degree_square,←Finset.sum_mul,total_marks] at he
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,total_marks] at hu
  have ht : (∑ i, (fan p i).card)=2*(live p).card := by
    simp only [fan_card,count_ports]
  rw [ht] at he hu
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
