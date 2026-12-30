import SevenEdge5

/-! Select a survivor set of minimum size reaching the starting payoff,
keeping all original input coordinates and the entire original table. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse
open TriMatch LeafPeel SevenEdge5 OddConnected
noncomputable section
variable {n k : ℕ} {S U : Finset (Fin n)} {p : Die n → I} {t : Table n}
  {a : I} {w : ℝ} {i j : Fin n}

def IrreduciblePay (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (a : I) :=
  ∀ U ⊆ S, ∀ r : ℕ, 0<r → U.card + 2*r=S.card → ∀ b : I,
    floorPay p t U (k+r) b < floorPay p t S k a

theorem minimize (p : Die n → I) (t : Table n) (S : Finset (Fin n)) (k : ℕ) (a : I) :
    ∃ (U : Finset (Fin n)) (b : I) (r : ℕ), U⊆S ∧ U.card+2*r=S.card ∧
      floorPay p t S k a ≤ floorPay p t U (k+r) b ∧ IrreduciblePay p t U (k+r) b := by
  by_cases h : IrreduciblePay p t S k a
  · exact ⟨S,a,0,Finset.Subset.refl _,by omega,le_rfl,h⟩
  unfold IrreduciblePay at h
  push Not at h
  obtain ⟨T,hT,r,hr,hc,b,hb⟩ := h
  obtain ⟨V,c,l,hV,h1,h2,h3⟩ := minimize p t T (k+r) b
  refine ⟨V,c,r+l,hV.trans hT,by omega,?_⟩
  rw [←Nat.add_assoc]
  exact ⟨hb.trans h2,h3⟩
termination_by S.card
decreasing_by omega

def Expands (p : Die n → I) (S : Finset (Fin n)) :=
  ∀ A ⊆ S, ∀ C ⊆ S, A.Nonempty →
    (∀ i∈A, ∀ j∈A, ¬Adj p i j) →
    (∀ i∈A, ∀ j∈S, Adj p i j → j∈C) → A.card<C.card

def Joined (p : Die n → I) (S : Finset (Fin n)) :=
  ∀ A B : Finset (Fin n), S=A∪B → Disjoint A B → A.Nonempty → B.Nonempty →
    ∃ i∈A, ∃ j∈B, Adj p i j

theorem expansion (hm : IrreduciblePay p t S k a) (hh : HallFree p S) : Expands p S := by
  intro A hA C hC hne hi hu
  let D := C \ A
  have hs : D⊆S := Finset.sdiff_subset.trans hC
  have hd : Disjoint A D := Finset.disjoint_sdiff
  have hN : ∀ i∈A, ∀ j∈S, Adj p i j → j∈D :=
    fun i hx j hy he => Finset.mem_sdiff.mpr ⟨hu i hx j hy he,fun h0 => hi i hx j h0 he⟩
  have hle : A.card ≤ D.card := le_of_not_gt fun h =>
    hh ⟨A,D,hA,hs,hd,h,hi,hN⟩
  rcases hle.eq_or_lt with he|he
  · obtain ⟨b,hb⟩ := hall_eq_peel (k:=k) p t hA hne hi hN a
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hA hs)
    rw [Finset.card_union_of_disjoint hd] at hc
    exact ((hm _ Finset.sdiff_subset _ hne.card_pos (by omega) b).not_ge hb).elim
  exact he.trans_le (Finset.card_le_card Finset.sdiff_subset)

lemma min_degree (he : Expands p S) (hi : i∈S) : 2≤(adjSet p S i).card := by
  have hu := he {i} (Finset.singleton_subset_iff.mpr hi) (adjSet p S i)
    (fun _ h => (mem_adjSet.mp h).1) (Finset.singleton_nonempty i)
    (by simp only [Finset.mem_singleton]; rintro _ rfl _ rfl h;exact h.ne rfl)
    (by simp only [Finset.mem_singleton]; rintro _ rfl j hj h;exact mem_adjSet.mpr ⟨hj,h⟩)
  rw [Finset.card_singleton] at hu
  exact hu

lemma no_even (hm : IrreduciblePay p t S k a)
    {A B : Finset (Fin n)} (he : S=A∪B) (hd : Disjoint A B) (ha : A.Nonempty)
    (h : ∀ i∈A, ∀ j∈B, ¬Adj p i j) : ¬Even A.card := by
  rintro ⟨r,hr⟩
  subst S
  have hc := ha.card_pos
  obtain ⟨b,hb⟩ := even_comp_peel (k:=k) p t hd h (r:=r) (by omega) (by omega) a
  exact (hm B Finset.subset_union_right r (by omega)
    (by rw [Finset.card_union_of_disjoint hd];omega) b).not_ge hb

theorem connected (ho : Odd n) (hs : n=S.card+2*k) (hm : IrreduciblePay p t S k a) :
    Joined p S := by
  intro A B he hd ha hb
  by_contra! h
  have h1 := no_even hm he hd ha h
  have h2 := no_even hm (he.trans (Finset.union_comm A B)) hd.symm hb
    (fun j hj i hi hu => h i hi j hj hu.symm)
  rw [Nat.even_iff] at h1 h2
  rw [he,Finset.card_union_of_disjoint hd] at hs
  obtain ⟨_,_⟩ := ho
  omega

theorem no_pair (hm : IrreduciblePay p t S k a) : terminal p t S := by
  intro i j A hij hi hj he hp
  subst S
  obtain ⟨u,hu⟩ := (passes_iff p t hij hi hj).mp hp
  obtain ⟨b,hb⟩ := equalize a u k
  have h (c : Bool) : prob a c^k*col p t (insert i (insert j A)) c≤
      prob b c^(k+1)*col p t A c := by
    apply le_trans (mul_le_mul_of_nonneg_left (hu c) (pow_nonneg (prob_nonneg a c) k))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb c) (col_nn _ _ _ _)
  apply (hm A ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) 1 (by decide)
    (by rw [Finset.card_insert_of_notMem (by simp [hij,hi]),Finset.card_insert_of_notMem hj]) b).not_ge
  exact min_le_min (h true) (h false)

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddKernel
