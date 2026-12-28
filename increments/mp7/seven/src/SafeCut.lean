import CutThree
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire
noncomputable section
namespace Wire
variable {p : Bias} {t : Tab} {w x : ℝ} {z : Roll} {i j : Player} {S : Team}

def Apart (p : Bias) (S : Team) :=
  ∀ i ∈ S, ∀ j ∈ S, i≠j → ¬Link p i j

lemma separated_ports (hne : i≠j) (hl : ¬Link p i j) :
    Disjoint (ports p i) (ports p j) := by
  apply Finset.disjoint_left.mpr
  intro d hd he
  obtain ⟨h0,hx⟩ := Finset.mem_filter.mp hd
  exact hl ⟨hne,(spoke_only hne hx (Finset.mem_filter.mp he).2) ▸ h0⟩

lemma apart_avg (ha : Apart p S) (z : Roll) (t : Tab) (b : Bool) :
    avg p (fun y => ∏ i ∈ S, track p t i b z y) = ∏ i ∈ S, avg p (track p t i b z) := by
  induction S using Finset.induction_on with
  | empty => simp [avg_one]
  | @insert i S hi ih =>
    have hr : Apart p S :=
      fun j hj k hk => ha _ (Finset.mem_insert_of_mem hj) _ (Finset.mem_insert_of_mem hk)
    have h (j : Player) (hj : j ∈ S) : Disjoint (ports p i) (ports p j) := by
      have hne : i≠j := by rintro rfl;contradiction
      exact separated_ports hne (ha i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne)
    have he : Uses (ports p i)ᶜ (fun y => ∏ j ∈ S, track p t j b z y) := by
      intro u v hu
      apply Finset.prod_congr rfl
      intro j hj
      exact track_uses _ _ _ _ _ u v (fun d hd =>
        hu d (Finset.mem_compl.mpr (Finset.disjoint_right.mp (h _ hj) hd)))
    simp only [Finset.prod_insert hi]
    rw [(track_uses p t i b z).indep he (Finset.disjoint_left.mpr fun _ h0 h1 =>
      (Finset.mem_compl.mp h1) h0),ih hr]

lemma apart_dominates (ht : Least p t (value 7) w) (ha : Apart p S)
    (hz : 0 < mass p z) (b : Bool) :
    value 7 ≤ ∏ i ∈ S, avg p (track p t i b z) := by
  have he : winMass t b p=value 7 := by cases b;exact ht.balancedT;exact ht.balancedH
  rw [←he,←apart_avg ha z]
  apply avg_support_le
  intro y hy
  simp only [track_good hz hy]
  exact win_le_raw t b S y

lemma apart_small (ht : Least p t (value 7) w) (ha : Apart p S) : S.card ≤ 3 := by
  obtain ⟨z,hz⟩ := ht.winning true
  have h0 : 0 ≤ value 7 := le_trans (by norm_num [Vlo]) lower_numeric.le
  have h1 := apart_dominates ht ha hz.1 true
  have h2 := apart_dominates ht ha hz.1 false
  have h3 := mul_le_mul h1 h2 h0 (h0.trans h1)
  rw [←sq,←Finset.prod_mul_distrib] at h3
  have h4 : value 7^2 ≤ (1/4:ℝ)^S.card := by
    apply h3.trans
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro i _
      have hx (b : Bool) : 0 ≤ avg p (track p t i b z) :=
        avg_nonneg (fun y => (face_range b (output t i (patch (ports p i) z y))).1) _
      exact mul_nonneg (hx true) (hx false)
    intro i _
    have hu : avg p (track p t i false z)=1-avg p (track p t i true z) :=
      avg_compl p (track p t i true z)
    rw [hu]
    linarith only [sq_nonneg (2*avg p (track p t i true z)-1)]
  by_contra! hn
  have h5 := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1)
    (show 4 ≤ S.card by omega)
  linarith only [necessary_product,h4,h5]

open Classical in
def fan (p : Bias) (i : Player) : Team := Finset.univ.filter (Link p i)
lemma mem_fan : j ∈ fan p i ↔ Link p i j := by
  classical
  simp [fan]

def WideCuts (p : Bias) : Prop :=
  ∀ (i j : Player), i≠j → ¬Link p i j → 3 ≤ (fan p i ∪ fan p j).card

theorem wide_cuts (ht : Least p t (value 7) w) (hx : x ∈ Set.Ioo (0:ℝ) 1) (he : rootEq x)
    (hv : headScore 2 x (pairBias x)<value 7) : WideCuts p := by
  intro i j hij hne
  by_contra! hn
  let T := insert i (insert j (fan p i ∪ fan p j))
  have h0 : T.card ≤ 4 := by
    have h1 := Finset.card_insert_le j (fan p i ∪ fan p j)
    have h2 := Finset.card_insert_le i (insert j (fan p i ∪ fan p j))
    unfold T
    omega
  have h1 : 3 ≤ Tᶜ.card := by
    rw [Finset.card_compl]
    change 3 ≤ 7-T.card
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<Tᶜ.card by omega)
  obtain ⟨b,hb,c,hd,hbc⟩ := Finset.one_lt_card.mp (show 1<(Tᶜ.erase a).card by
    rw [Finset.card_erase_of_mem ha];omega)
  obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca,hd⟩ := Finset.mem_erase.mp hd
  let S : Team := {a,b,c}
  have hS : S ⊆ Tᶜ := by simp [S,Finset.insert_subset_iff,ha,hb,hd]
  have hc : S.card=3 := by simp [S,hba.symm,hca.symm,hbc]
  have hh (u : Player) (hu : u∈S) :
      u≠i ∧ u≠j ∧ ¬Link p i u ∧ ¬Link p j u := by
    have hp := Finset.mem_compl.mp (hS hu)
    simpa [T,mem_fan] using hp
  have hi : IsolatedFrom p i S := ⟨fun h => (hh i h).1 rfl,fun u h => (hh u h).2.2.1⟩
  have hj : IsolatedFrom p j S := ⟨fun h => (hh j h).2.1 rfl,fun u h => (hh u h).2.2.2⟩
  exact hv.not_ge (cut_three ht hc hi hj hij hne hx he)

end Wire

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
