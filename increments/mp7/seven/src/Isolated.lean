import Hit
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {b : Bool} {d e : Axis} {G : Team} {i : Player}

lemma common_three (hne : d ≠ e) (hd : i ∈ d.val) (he : i ∈ e.val) :
    (d.val ∪ e.val).card = 3 := by
  have hc := Finset.card_union_add_card_inter d.val e.val
  have h1 := d.property
  have h2 := e.property
  have h3 : 0 < (d.val ∩ e.val).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hd,he⟩⟩
  have hu : 2 < (d.val ∪ e.val).card := by
    by_contra! h
    have h4 : d.val = d.val ∪ e.val :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have h5 : e.val = d.val ∪ e.val :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hne (Subtype.ext (h4.trans h5.symm))
  omega

lemma needed_two (hd : Forces t p d b) (he : Forces t p e b) (hne : d ≠ e)
    (hG : G.card=3) (hdG : d.val ⊆ G) (heG : e.val ⊆ G) :
    winMass t b p ≤ prob (p d) b * prob (p e) b * rest t p b G ^ 2 := by
  have hh : Gate t p b G (fun z => lamp d b z * lamp e b z) := by
    constructor
    · exact ((lamp_uses d b).union (lamp_uses e b)).weaken
        (Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hdG⟩)) (Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heG⟩)))
    · exact fun z => mul_nonneg (lamp_range _ _ z).1 (lamp_range _ _ z).1
    · intro z hz hw
      simp [lamp,hd z ⟨hz,hw⟩,he z ⟨hz,hw⟩]
  have hv := hh.triple hG
  rwa [(lamp_uses d b).indep (lamp_uses e b) (by simp [hne]) p,lamp_mass,lamp_mass] at hv

lemma disjoint_decoders (hh : BenchmarkSize t p)
    (hd : Decodes t p d) (he : Decodes t p e) (hne : d ≠ e) : Disjoint d.val e.val := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  let G := d.val ∪ e.val
  have hc : G.card=3 := common_three hne hi hj
  have h0 (b) := needed_two (hd b) (he b) hne hc Finset.subset_union_left Finset.subset_union_right
  have hu := mul_le_mul (h0 true) (h0 false) (win_nonneg _ _ _) ((win_nonneg _ _ _).trans (h0 true))
  have cap (x : ℝ) : x*(1-x) ≤ 1/4 := by linarith only [sq_nonneg (2*x-1)]
  have hf : 0 ≤ rest t p true G*(1-rest t p true G) :=
    mul_nonneg (rest_nn _ _ _ _) ((rest_flip t p true hc) ▸ rest_nn t p (!true) G)
  have heq : rest t p false G = 1-rest t p true G := rest_flip t p true hc
  have hw := mul_le_mul (mul_le_mul (cap (p d)) (cap (p e))
      (mul_nonneg (p e).property.1 (sub_nonneg.mpr (p e).property.2)) (by norm_num))
    (pow_le_pow_left₀ hf (cap _) 2) (sq_nonneg _) (by norm_num)
  rw [heq] at hu
  change 619/1000 < 128*(winMass t true p * winMass t false p) at hh
  simp only [prob,Bool.false_eq_true,↓reduceIte] at hu
  linarith only [hu,hw,hh]

def Isolated (p : Bias) (d : Axis) :=
  d ∈ live p ∧ ∀ e ∈ live p, d ≠ e → Disjoint d.val e.val

lemma other_vertex (he : i ∈ e.val) : ∃ j, i ≠ j ∧ e.val={i,j} := by
  obtain ⟨a,c,hac,h⟩ := Finset.card_eq_two.mp e.property
  rw [h] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact ⟨_,hac,h⟩
  · exact ⟨_,hac.symm,h.trans (Finset.pair_comm _ _)⟩

theorem Decodes.isolated (hd : Decodes t p d) (hl : Least p t (value 7) w) :
    Isolated p d := by
  refine ⟨hd.live_axis hl,?_⟩
  intro e he hne
  apply Finset.disjoint_left.mpr
  intro i hi hje
  obtain ⟨j,hij,hpair⟩ := other_vertex hje
  obtain ⟨v,hu⟩ := hd.copy_optimal hl
  have hh : Decodes t p e := by
    apply hl.leaf (i:=j)
    intro f hf hj
    by_contra hfe
    obtain ⟨z,_,_,_,_,a,ha,haf,hw⟩ := hu.pivot he hf (Ne.symm hfe) true
    rw [hpair] at ha
    have hai : a=i := by simpa [show a≠j from fun heq => haf (heq.symm ▸ hj)] using ha
    subst a
    apply hw
    rw [copyAt_in _ hi,copyAt_in _ hi,Function.update_of_ne hne]
  exact Finset.disjoint_left.mp (disjoint_decoders hl.size hd hh hne) hi hje

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
