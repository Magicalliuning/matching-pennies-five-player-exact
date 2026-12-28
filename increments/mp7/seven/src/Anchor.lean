import WireGraph
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

def Internal (p : Bias) (i : Player) := 1 < (ports p i).card
def beyond (i j k : Player) := (outside i j).erase k

structure Anchor (p : Bias) (w : ℝ) (b : Bool) (i j k : Player) : Prop where
  ij : Link p i j
  ik : Link p i k
  jk : Link p j k
  cover : side w b ≤ edge p b i j * (load p b i (beyond i j k)*load p b j (beyond i j k))
  left : edge p b i k < load p b j (beyond i j k)
  right : edge p b j k < load p b i (beyond i j k)

variable {p : Bias} {t : Tab} {w : ℝ} {i j k l u r : Player} {b : Bool}

lemma outside_flip (i j : Player) : outside i j=outside j i :=
  congrArg (fun A : Team => Aᶜ) (Finset.pair_comm i j)

lemma Anchor.flip (h : Anchor p w b i j k) : Anchor p w b j i k := by
  have he : beyond j i k=beyond i j k := by rw [beyond,beyond,outside_flip j i]
  refine ⟨h.ij.flip,h.jk,h.ik,?_,?_,?_⟩
  · rw [he,edge_symm p b j i,mul_comm (load _ _ j _)]
    exact h.cover
  · rw [he];exact h.right
  · rw [he];exact h.left

lemma beyond_mem (hi : l≠i) (hj : l≠j) (hk : l≠k) : l ∈ beyond i j k := by
  simp [beyond,outside,hi,hj,hk]

lemma Anchor.less (h : Anchor p w b i j k) (hi : l≠i) (hj : l≠j) (hk : l≠k) :
    edge p b j k < edge p b i l := h.right.trans_le (load_one _ _ _ (beyond_mem hi hj hk))

lemma Anchor.two (h : Anchor p w b i j k) (hl : l ∈ beyond i j k)
    (hu : u ∈ beyond i j k) (hne : u≠l) :
    side w b ≤ edge p b i l*edge p b i u := by
  refine h.cover.trans ?_
  exact (mul_le_of_le_one_left (mul_nonneg (load_pos _ _ _ _).le (load_pos _ _ _ _).le)
    (edge_le _ _ _ _)).trans
    ((mul_le_of_le_one_right (load_pos _ _ _ _).le (load_le _ _ _ _)).trans
      (load_two _ _ _ hl hu hne))

lemma Anchor.unique (h : Anchor p w b i j k) (h' : Anchor p w b i j l) : k=l := by
  by_contra hn
  have h0 := h.less h'.ik.1.symm h'.jk.1.symm (Ne.symm hn)
  have h1 := h'.flip.less h.jk.1.symm h.ik.1.symm hn
  exact lt_asymm h0 h1

lemma Anchor.trans (h : Anchor p w b i j k) (h' : Anchor p w b i k u) : j=u := by
  by_contra hn
  have h0 := h.less h'.ik.1.symm (Ne.symm hn) h'.jk.1.symm
  have h1 := h'.flip.less h.jk.1 h.ij.1.symm hn
  rw [edge_symm p b k j] at h1
  exact lt_asymm h0 h1

lemma Link.internal_of_shared (h : Link p i j) (h' : Link p i k) (hne : j≠k) : Internal p i := by
  apply Finset.one_lt_card.mpr
  exact ⟨_,h.ports,_,h'.ports,fun he => hne
    (spoke_unique (by simp [nbrs,h.1.symm]) (by simp [nbrs,h'.1.symm]) he)⟩

lemma Anchor.deep (h : Anchor p w b i j k) : Internal p i ∧ Internal p j ∧ Internal p k :=
  ⟨h.ij.internal_of_shared h.ik h.jk.1,h.ij.flip.internal_of_shared h.jk h.ik.1,
    h.ik.flip.internal_of_shared h.jk.flip h.ij.1⟩

lemma Link.raise (h : Link p i j) (ht : Least p t (value 7) w) (hi : Internal p i) :
    Internal p j := by
  by_contra hn
  have he : ∀ d ∈ live p, j ∈ d.val → d=spoke i j := by
    intro d hd hj
    by_contra hne
    have hp : spoke i j ∈ Wire.ports p j := by rw [←spoke_symm h.1];exact h.flip.ports
    exact hn (Finset.one_lt_card.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hj⟩,_,hp,hne⟩)
  have hd := (ht.leaf he).isolated ht
  obtain ⟨a,ha,hne⟩ := Finset.exists_mem_ne hi (spoke i j)
  obtain ⟨ha,hm⟩ := Finset.mem_filter.mp ha
  exact Finset.disjoint_left.mp (hd.2 _ ha hne.symm) (by simp [spoke,h.1]) hm

theorem choose_anchor (ht : Least p t (value 7) w) (hij : Link p i j)
    (hi : Plain p t i b) (hj : Plain p t j b) (hii : Internal p i) :
    ∃ k, Anchor p w b i j k := by
  have hjj := hij.raise ht hii
  have h1 := weight_strict ht hi hii
  have h2 := weight_strict ht hj hjj
  rw [load_outside hij.1] at h1
  rw [load_other hij.1] at h2
  let d := spoke i j
  let K := fun u => wire p i u ∪ wire p j u
  have he : d.valᶜ=outside i j := by simp [d,spoke,hij.1,outside]
  have hx (u) (_ : u ∈ d.valᶜ) : K u ⊆ extAt d.valᶜ u := by
    refine Finset.union_subset (wire_ext ?_) (wire_ext ?_) <;> rw [he] <;> simp [outside]
  have hy (u) (_ : u ∈ d.valᶜ) (a) (ha : a ∈ K u) : Forces t p a b :=
    (Finset.mem_union.mp ha).elim (hi.arm) (hj.arm)
  have h0 := alternative ht hij.2 (hi _ hij.ports) K hx hy
  change (side w b)^2 ≤ prob (p d) b ^ 2 * (∏ a ∈ d.valᶜ, probSet p b (K a)) ∨
    ∃ u ∈ d.valᶜ, side w b ≤ prob (p d) b *
      (∏ a ∈ (d.valᶜ).erase u, probSet p b (K a)) at h0
  have hd : prob (p d) b=edge p b i j := hij.eq.symm
  rw [he,hd] at h0
  rcases h0 with h0|⟨k,hk,hk'⟩
  · have h3 := mul_lt_mul_of_pos_right h1
      (mul_pos (edge_pos p b i j) (load_pos p b j (outside i j)))
    have h4 := mul_lt_mul_of_pos_left h2 (side_pos ht.weight b)
    unfold K at h0
    rw [double_wire p b hij.1] at h0
    exfalso;linarith only [h0,h3,h4]
  · unfold K at hk'
    rw [double_wire p b hij.1] at hk'
    rw [load_take p b i hk] at h1
    rw [load_take p b j hk] at h2
    have h3 : edge p b i k < load p b j (beyond i j k) := by
      apply lt_of_mul_lt_mul_left _
        (mul_nonneg (edge_pos p b i j).le (load_pos p b i (beyond i j k)).le)
      unfold beyond
      linarith only [h1,hk']
    have h4 : edge p b j k < load p b i (beyond i j k) := by
      apply lt_of_mul_lt_mul_left _
        (mul_nonneg (edge_pos p b i j).le (load_pos p b j (beyond i j k)).le)
      unfold beyond
      linarith only [h2,hk']
    exact ⟨k,hij,link_of_lt (h3.trans_le (load_le _ _ _ _)),
      link_of_lt (h4.trans_le (load_le _ _ _ _)),hk',h3,h4⟩

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
