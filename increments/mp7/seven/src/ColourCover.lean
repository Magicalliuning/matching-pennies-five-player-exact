import SupportCount
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
variable {p q : Bias} {S : Team} {i j : Player}

def Covers (p : Bias) (S : Team) := ∀ d∈live p, ∃ i∈S, i∈d.val

lemma fan_sub (p : Bias) (i : Player) : fan p i⊆vertices p := by
  intro j hj
  exact live_at (mem_fan.mp hj).flip

lemma fan_self (p : Bias) (i : Player) : i∉fan p i := fun h => (mem_fan.mp h).1 rfl

lemma cover_one (hi : i∈vertices p) (hc : Covers p {i}) :
    (live p).card < (vertices p).card := by
  have he : live p ⊆ ports p i := by
    intro d hd
    obtain ⟨a,ha,h⟩ := hc d hd
    rw [Finset.mem_singleton] at ha
    exact Finset.mem_filter.mpr ⟨hd,ha ▸ h⟩
  have hh := Finset.card_le_card he
  rw [←fan_card] at hh
  exact hh.trans_lt (Finset.card_lt_card ⟨fan_sub _ _,fun h => fan_self _ _ (h hi)⟩)

lemma cover_two (h : Thin p) (hi : i∈vertices p) (hne : i≠j) (hc : Covers p {i,j}) :
    (live p).card ≤ (vertices p).card := by
  have he : live p ⊆ ports p i ∪ ports p j := by
    intro d hd
    obtain ⟨a,ha,h⟩ := hc d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,h⟩)
  have h1 := Finset.card_le_card he
  have h2 := Finset.card_union_add_card_inter (ports p i) (ports p j)
  have h3 := Finset.card_union_add_card_inter (fan p i) (fan p j)
  rw [←fan_card,←fan_card] at h2
  have h4 := h i j hne
  have hsub := Finset.union_subset (fan_sub p i) (fan_sub p j)
  by_cases hl : Link p i j
  · have hu : 0<(ports p i∩ports p j).card := by
      have hf := hl.flip.ports
      rw [spoke_symm hne] at hf
      exact Finset.card_pos.mpr ⟨_,Finset.mem_inter.mpr ⟨hl.ports,hf⟩⟩
    have hh := Finset.card_le_card hsub
    omega
  have he' : i∉fan p i ∪ fan p j := by
    intro hu
    exact hl (mem_fan.mp ((Finset.mem_union.mp hu).resolve_left (fan_self p i))).flip
  have hh := Finset.card_lt_card (show fan p i ∪ fan p j ⊂ vertices p from
    ⟨hsub,fun h => he' (h hi)⟩)
  omega

lemma one_vertex (h : Covers p S) (hs : S.card≤1) (hp : 0<(live p).card) :
    (live p).card<(vertices p).card := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp hp
  obtain ⟨i,hi,he⟩ := h d hd
  have hS : {i}=S := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hi) (by simpa using hs)
  obtain ⟨j,hj,_⟩ := spoke_eq (d:=d) (p:=p) (i:=i) (Finset.mem_filter.mpr ⟨hd,he⟩)
  exact cover_one (live_at hj) (by rwa [hS])

lemma two_vertices (h : Covers p S) (ht : Thin p) (hs : S.card≤2) :
    (live p).card≤(vertices p).card := by
  rcases Nat.eq_zero_or_pos (live p).card with he|hp
  · omega
  by_cases h0 : S.card≤1
  · exact (one_vertex h h0 hp).le
  obtain ⟨d,hd⟩ := Finset.card_pos.mp hp
  obtain ⟨i,hi,he⟩ := h d hd
  obtain ⟨k,hk,_⟩ := spoke_eq (d:=d) (p:=p) (i:=i) (Finset.mem_filter.mpr ⟨hd,he⟩)
  have hu : (S.erase i).card=1 := by rw [Finset.card_erase_of_mem hi];omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hu
  have hv : i≠j := fun h => Finset.notMem_erase i S (by rw [hj,h];simp)
  have ht' : ({i,j}:Team)=S := by rw [←hj,Finset.insert_erase hi]
  exact cover_two ht (live_at hk) hv (by rwa [ht'])

structure Counts (n m d : ℕ) : Prop where
  limit : 10*m≤n*n+7*n
  size : n≤7
  none : d=7 → m=0
  one : 6≤d → 0<m → m<n
  two : 5≤d → m≤n

lemma counts (ht : Thin p) (hc : Covers p (vertices q)ᶜ) :
    Counts (vertices p).card (live p).card (vertices q).card := by
  have he : (vertices q)ᶜ.card=7-(vertices q).card := by rw [Finset.card_compl];rfl
  refine ⟨support_count ht,(Finset.card_le_univ _).trans_eq rfl,?_,
    fun h => one_vertex hc (by omega),fun h => two_vertices hc ht (by omega)⟩
  intro h
  by_contra! hh
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hh)
  obtain ⟨i,hi,_⟩ := hc d hd
  have hu := Finset.card_pos.mpr ⟨i,hi⟩
  omega

lemma joint {n m d e : ℕ} (a : Counts n m d) (b : Counts d e n) : m+e≤10 := by
  have h (n m d : ℕ) (a : Counts n m d) :
      m≤9 ∧ (n≤6 → m≤7) ∧ (n≤5 → m≤6) ∧ (n≤4 → m≤4) ∧ (n≤3 → m≤3) := by
    have ha := a.limit
    have hb := a.size
    have bound (j : ℕ) (hj : n≤j) : 10*m≤j*j+7*j :=
      ha.trans (Nat.add_le_add (Nat.mul_le_mul hj hj) (Nat.mul_le_mul_left _ hj))
    have h0 := bound 7 hb
    refine ⟨by omega,?_,?_,?_,?_⟩
    · intro hh;have := bound 6 hh;omega
    · intro hh;have := bound 5 hh;omega
    · intro hh;have := bound 4 hh;omega
    intro hh;have := bound 3 hh;omega
  have h1 := h n m d a
  have h2 := h d e n b
  obtain ⟨_,_,_,_,_⟩ := a
  obtain ⟨_,_,_,_,_⟩ := b
  omega

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.SquareCount
