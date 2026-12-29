import SquareCorner

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player} {w : ℝ}

def Thin (p : Bias) :=
  ∀ i j : Player, i≠j → (fan p i ∩ fan p j).card≤1

def forced (p : Bias) (t : Tab) (b : Bool) : Batch :=
  open Classical in (live p).filter fun d => Forces t p d b

lemma mem_forced {d : Axis} {b : Bool} :
    d ∈ forced p t b ↔ d∈live p ∧ Forces t p d b := by
  classical
  simp [forced]

lemma val (hne : i≠j) : (spoke i j).val={i,j} := by simp [spoke,hne]

lemma rectangle (hij : i≠j) (hkl : k≠l) (hik : i≠k) (hil : i≠l)
    (hjk : j≠k) (hjl : j≠l) :
    ∃ s : SquareEdges, s.axes={spoke i k,spoke j l,spoke i l,spoke j k} := by
  have h1 := val hik
  have h2 := val hjl
  have h3 := val hil
  have h4 := val hjk
  refine ⟨⟨spoke i k,spoke j l,spoke i l,spoke j k,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro he
    have h : i∈(spoke j l).val := by rw [←he,h1];simp
    simp [h2,hij,hil] at h
  · intro he
    have h : k∈(spoke i l).val := by rw [←he,h1];simp
    simp [h3,hik.symm,hkl] at h
  · intro he
    have h : i∈(spoke j k).val := by rw [←he,h1];simp
    simp [h4,hij,hik] at h
  · intro he
    have h : j∈(spoke i l).val := by rw [←he,h2];simp
    simp [h3,hij.symm,hjl] at h
  · intro he
    have h : l∈(spoke j k).val := by rw [←he,h2];simp
    simp [h4,hjl.symm,hkl.symm] at h
  · intro he
    have h : i∈(spoke j k).val := by rw [←he,h3];simp
    simp [h4,hij,hik] at h
  · simp [h1,h2,hij.symm,hil.symm,hjk,hkl.symm]
  · simp [h3,h4,hij.symm,hik.symm,hjl,hkl]
  ext a
  simp only [h1,h2,h3,h4,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

lemma thin (h : Least p t (value 7) w) (b : Bool) : Thin (prior (forced p t b)) := by
  intro i j hij
  apply Finset.card_le_one.mpr
  intro k hk l hl
  by_contra hkl
  obtain ⟨hik,hjk⟩ := Finset.mem_inter.mp hk
  obtain ⟨hil,hjl⟩ := Finset.mem_inter.mp hl
  rw [mem_fan,Link,prior_live] at hik hil hjk hjl
  obtain ⟨s,hs⟩ := rectangle hij hkl hik.1 hil.1 hjk.1 hjl.1
  have hsub : s.axes⊆forced p t b := by
    rw [hs]
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact hik.2
    · exact hjl.2
    · exact hil.2
    exact hjk.2
  exact s.impossible h ⟨fun _ ha => (mem_forced.mp (hsub ha)).1,
    fun _ ha => (mem_forced.mp (hsub ha)).2⟩

lemma induced_even (p : Bias) (S : Team) :
    ∃ n : ℕ, (∑ i∈S, (S∩fan p i).card)=2*n := by
  let E := (live p).filter fun d => d.val⊆S
  let q := prior E
  have he : live q=E := prior_live E
  have hl (i : Player) : fan q i=if i∈S then S∩fan p i else ∅ := by
    ext j
    by_cases h : i=j
    · subst j
      split <;> simp [mem_fan,Link]
    split
    · rename_i hi
      simp [mem_fan,Link,h,he,E,val h,Finset.insert_subset_iff,hi,and_comm]
    rename_i hi
    simp [mem_fan,Link,h,he,E,val h,Finset.insert_subset_iff,hi]
  refine ⟨(live q).card,?_⟩
  rw [←count_ports]
  simp only [←fan_card,hl]
  have hh (i : Player) : (if i∈S then S∩fan p i else ∅).card =
      if i∈S then (S∩fan p i).card else 0 := by split <;> simp
  simp only [hh,←Finset.sum_filter]
  simp

lemma two_walk (p : Bias) (i : Player) :
    (∑ j∈fan p i, (fan p j).card)=∑ j : Player, (fan p i ∩ fan p j).card := by
  have hf (j : Player) : (fan p j).card=∑ k : Player, if j∈fan p k then 1 else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_fan]
    exact ⟨Link.flip,Link.flip⟩
  conv_lhs => arg 2;ext j;rw [hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact congrArg Finset.card (by ext k;simp)

lemma one_row (h : Thin p) (i : Player) :
    (∑ j∈fan p i, (fan p j).card) + (if (fan p i).card=3 then 1 else 0)
      ≤ (fan p i).card+6 := by
  let g (j : Player) := (fan p i∩fan p j).card
  let f (j : Player) := if j=i then (fan p i).card else 1
  have h0 (j : Player) (_ : j∈Finset.univ) : g j≤f j := by
    by_cases e : j=i
    · simp [g,f,e]
    exact (h i j (Ne.symm e)).trans_eq (by simp [f,e])
  have hf : (∑ j, f j)=(fan p i).card+6 := by
    rw [←Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
    have hh : (∑ j∈Finset.univ.erase i,f j)=∑ _j∈Finset.univ.erase i,(1:ℕ) := by
      exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [hh,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp [f,Player]
  rw [two_walk,←hf]
  split
  · rename_i he
    have hm : ∃ j∈Finset.univ, g j<f j := by
      by_contra! hn
      obtain ⟨n,hp⟩ := induced_even p (fan p i)
      have hu (j) (hj : j∈fan p i) : (fan p i∩fan p j).card=1 := by
        have hne := (mem_fan.mp hj).1.symm
        exact (le_antisymm (h0 j (Finset.mem_univ j)) (hn j (Finset.mem_univ j))).trans
          (if_neg hne)
      rw [Finset.sum_congr rfl hu,Finset.sum_const,smul_eq_mul,mul_one,he] at hp
      omega
    exact Nat.succ_le_of_lt (Finset.sum_lt_sum h0 hm)
  rw [add_zero]
  exact Finset.sum_le_sum h0

lemma degree_square (p : Bias) :
    (∑ i : Player, ∑ j∈fan p i, (fan p j).card)=∑ j : Player, (fan p j).card^2 := by
  have hf (i) : (∑ j∈fan p i, (fan p j).card)=
      ∑ j : Player, if i∈fan p j then (fan p j).card else 0 := by
    have he : Finset.univ.filter (fun j => i∈fan p j)=fan p i := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_fan]
      exact ⟨Link.flip,Link.flip⟩
    rw [←Finset.sum_filter,he]
  simp only [hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_filter,show Finset.univ.filter (fun i => i∈fan p j)=fan p j by ext;simp,
    Finset.sum_const,smul_eq_mul,sq]

lemma count (h : Thin p) : (live p).card≤9 := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one_row h i)
  have h0 (d : ℕ) : 6*d ≤ d^2+(if d=3 then 1 else 0)+8 := by
    split
    · subst d;decide
    rename_i hd
    rcases lt_or_gt_of_ne hd with hu|hu
    · nlinarith
    nlinarith
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h0 (fan p i).card)
  simp only [Finset.sum_add_distrib,degree_square] at he
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hu
  have ht : (∑ i, (fan p i).card)=2*(live p).card := by
    simp only [fan_card,count_ports]
  rw [ht,Finset.sum_const] at he
  rw [ht,Finset.sum_const] at hu
  simp only [Finset.card_univ,smul_eq_mul] at he hu
  have hc : Fintype.card Player=7 := rfl
  rw [hc] at he hu
  omega

theorem forced_card (h : Least p t (value 7) w) (b : Bool) :
    (forced p t b).card≤9 := by
  have hh := count (thin h b)
  rwa [prior_live] at hh

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
