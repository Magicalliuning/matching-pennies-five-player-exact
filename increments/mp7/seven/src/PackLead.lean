import QuarticSplit

/-! Packing directed edges in the seven-player game. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Packing
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section
variable {p : Bias} {t : Tab} {i j k l : Player} {A B C U : Team}

def Link (p : Bias) (t : Tab) (A : Team) :=
  ∃ i j, A={i,j} ∧ Lead p t i j

lemma Link.card (ha : Link p t A) : A.card = 2 := by
  obtain ⟨i,j,rfl,h⟩ := ha
  simp [h.1]

lemma Link.carries (ha : Link p t A) (ht : Admissible t) :
    Quartic.carries t p A := by
  obtain ⟨i,j,rfl,h⟩ := ha
  exact ⟨i,j,rfl,h.1,h.level ht |>.le⟩

lemma Link.extend (ha : Link p t A) (hi : i∉A) (hj : j∈A) (h : Lead p t i j) :
    Core p t (insert i A) := by
  obtain ⟨a,b,rfl,hab⟩ := ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj
  rcases hj with rfl|rfl
  · exact ⟨⟨i,j,b,hi.1,hab.1,Ne.symm hi.2⟩,rfl,h,.inl hab⟩
  · exact ⟨⟨i,j,a,hi.2,hab.1.symm,Ne.symm hi.1⟩,
      by simp only [Triangle.team,Finset.pair_comm a j],h,.inr hab⟩

lemma core_bound (ht : Admissible t) (ha : Core p t A) :
    4^A.card * lossSq t p A ≤ 301/500 := by
  obtain ⟨r,rfl,ha,hb⟩ := ha
  rw [r.team_card,show (4:ℝ)^3=64 by norm_num]
  exact Quartic.triple_price ht ha hb

def Large (p : Bias) (t : Tab) := (161/200)*(301/500) < productScore p t ^ 2

lemma meet (ht : Admissible t) (h : Large p t) (ha : Core p t A) (hb : Core p t B)
    (hd : Disjoint A B) : False := by
  have he := (two_groups t p hd).trans (mul_le_mul (core_bound ht ha) (core_bound ht hb)
    (mul_nonneg (by positivity) (loss_nn _ _ _)) (by norm_num))
  unfold Large at h
  linarith only [h,he]

theorem incoming (h : Large p t) (ht : Admissible t)
    (hi : ∀ j ∈ A, Lead p t j i) : A.card ≤ 3 := by
  have hS : A ⊆ nbrs i :=
    fun j hj => Finset.mem_erase.mpr ⟨(hi j hj).1,Finset.mem_univ _⟩
  let f (j : Player) := (sig p ht j (spoke j i) true).g2
  have hn (j : Player) : 0 ≤ f j := mul_nonneg (mul_nonneg (by norm_num) (Signal.U_nn _))
    (Signal.U_nn _)
  have hu : ∏ j ∈ nbrs i, f j ≤ ∏ j ∈ A, f j := by
    rw [←Finset.prod_sdiff hS]
    apply mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => hn _)
    apply Finset.prod_le_one (fun _ _ => hn _)
    intro j _
    exact (Signal.g_cost _ (Signal.cost_nn _)).trans (by norm_num)
  have hv : ∏ j ∈ A, f j ≤ (9/16:ℝ)^A.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hn _)
    intro j hj
    have hx := (hi j hj).2
    rw [as_cost p ht] at hx
    exact (Signal.g_cost _ hx.le).trans (by norm_num)
  by_contra! h4
  have he := (star_bound ht p i).trans (mul_le_mul_of_nonneg_left
    (hu.trans (hv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 4 ≤ A.card by omega)))) (by norm_num))
  unfold Large at h
  linarith only [he,h]

lemma two_links (h : Large p t) (ht : Admissible t) (hf : ∀ i, ∃ j, Lead p t i j) :
    ∃ A B, Link p t A ∧ Link p t B ∧ Disjoint A B := by
  choose f hf using hf
  obtain ⟨i,hi⟩ := odd_path f (fun j => (hf j).1)
  let r : Triangle := ⟨i,f i,f (f i),(hf i).1,(hf _).1,hi⟩
  by_contra! hn
  have key (x : Player) (hx : x∈r.teamᶜ) : Lead p t x (f i) := by
    have he (a b : Player) (hab : Lead p t a b) (hs : ({a,b}:Team) ⊆ r.team) :
        f x ∈ ({a,b} : Team) := by
      obtain ⟨k,hk,hk'⟩ := Finset.not_disjoint_iff.mp
        (hn _ _ ⟨a,b,rfl,hab⟩ ⟨x,f x,rfl,hf x⟩)
      rcases Finset.mem_insert.mp hk' with rfl|hk'
      · exact (Finset.mem_compl.mp hx (hs hk)).elim
      · rwa [←Finset.mem_singleton.mp hk']
    have h1 := he i (f i) (hf _) (by simp [r,Triangle.team,Finset.insert_subset_iff])
    have h2 := he (f i) (f (f i)) (hf _) (by simp [r,Triangle.team])
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
    have heq : f x = f i := h1.resolve_left (fun hx' =>
      (hf i).1 (hx'.symm.trans (h2.resolve_right (fun hz => hi (hz.symm.trans hx')))))
    exact heq ▸ hf x
  have hc := incoming h ht key
  rw [Finset.card_compl,r.team_card] at hc
  exact (by decide : ¬Fintype.card Player - 3 ≤ 3) hc

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Packing
