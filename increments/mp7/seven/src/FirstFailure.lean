import Falling

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p : Bias} {t : Tab} {w : ℝ} {d e : Axis} {b : Bool} {L : Batch}

def fails (t : Tab) (p : Bias) (b : Bool) (L : Batch) :=
  avg p (fun z => (1-stamp b L z)*win t (!b) z)

def increment (t : Tab) (p : Bias) (b : Bool) (L : Batch) (d : Axis) :=
  avg p (fun z => lamp d (!b) z*(stamp b L z*win t (!b) z))

lemma event_add (t : Tab) (p : Bias) (b : Bool) (hd : d ∉ L) :
    fails t p b (insert d L)=fails t p b L+increment t p b L d := by
  unfold fails increment
  rw [←avg_add]
  congr 1
  funext z
  have he : lamp d (!b) z=1-lamp d b z := by
    cases b <;> cases h : z d <;> simp [lamp,h]
  unfold stamp
  rw [Finset.prod_insert hd,he]
  ring

lemma increment_le (t : Tab) (p : Bias) (b : Bool) (hd : d ∉ L) :
    increment t p b L d ≤
      prob (p d) (!b)*avg p (fun z => stamp b L z*raw t (!b) d.valᶜ z) := by
  have he : Ignores (fun z => stamp b L z*raw t (!b) d.valᶜ z) d := by
    intro x y hh
    have hu := stamp_read b L x y (fun a ha => hh a (fun he => hd (he ▸ ha)))
    dsimp only
    rw [hu,raw_ignores t d (!b) x y hh]
  unfold increment
  rw [←pin_relabel p d (!b) _ he,←pin_mass_eq]
  apply avg_mono
  intro z
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (win_le_raw _ _ _ _) (stamp_valid _ _ _).1)
    (lamp_range _ _ _).1

lemma uncoloured (h : Least p t (value 7) w) (hL : L ⊆ live p)
    (hf : ∀ a ∈ L, Forces t p a b) :
    (1-side w b)*fails t p b L ≤ (1-probSet p b L)*value 7 := by
  induction L using Finset.induction_on with
  | empty => simp [fails,stamp,probSet,avg_const]
  | @insert d S hd ih =>
    have hp (a : Axis) (ha : a ∈ S) : a ∈ insert d S := Finset.mem_insert_of_mem ha
    have hh := ih ((Finset.subset_insert _ _).trans hL) (fun a ha => hf a (hp a ha))
    have h1 := Finset.mem_insert_self d S
    have hv := (hf d h1).cost (hL h1) h
    have hu := (increment_le t p b hd).trans
      (mul_le_mul_of_nonneg_left (against (raw_falls h.admissible d.valᶜ b) p S) (prob_nonneg _ _))
    have hw : 0 ≤ 1-side w b := by rw [←side_inv];exact (side_pos h.weight _).le
    have hi : probSet p b (insert d S)=prob (p d) b * probSet p b S := Finset.prod_insert hd
    rw [event_add _ _ _ hd,hi]
    rw [inv_prob] at hu
    linarith only [hh,mul_le_mul_of_nonneg_left hu hw,
      congrArg (fun x => (1-prob (p d) b)*probSet p b S*x) hv]

lemma uncoloured_strict (h : Least p t (value 7) w) (hL : L ⊆ live p)
    (hf : ∀ a ∈ L, Forces t p a b) (hc : 1 < L.card) :
    (1-side w b)*fails t p b L < (1-probSet p b L)*value 7 := by
  obtain ⟨d,hd,e,he,hne⟩ := Finset.one_lt_card.mp hc
  let S := L.erase d
  have hs : S ⊆ L := Finset.erase_subset _ _
  have hed : e ∈ S := Finset.mem_erase.mpr ⟨hne.symm,he⟩
  have hh := uncoloured h (hs.trans hL) (fun a ha => hf a (hs ha))
  have hv := (hf d hd).cost (hL hd) h
  have hi : d ∉ S := Finset.notMem_erase _ _
  have h1 := strict_against (raw_falls h.admissible d.valᶜ b) (hs.trans hL) hed
    (strict_raw h (hL hd) (hL he) hne.symm b)
  have hu := (increment_le t p b hi).trans_lt
    (mul_lt_mul_of_pos_left h1 (prob_live (hL hd) (!b)).1)
  have hw : 0 < 1-side w b := by rw [←side_inv];exact side_pos h.weight _
  have h2 : probSet p b L=prob (p d) b * probSet p b S :=
    (Finset.mul_prod_erase L _ hd).symm
  have h3 := event_add t p b hi
  rw [show insert d S=L from Finset.insert_erase hd] at h3
  rw [h2,h3]
  rw [inv_prob] at hu
  linarith only [hh,mul_lt_mul_of_pos_left hu hw,
    congrArg (fun x => (1-prob (p d) b)*probSet p b S*x) hv]

def ports (p : Bias) (i : Player) : Batch := (live p).filter (fun d => i ∈ d.val)
def weight (p : Bias) (b : Bool) (i : Player) := probSet p b (ports p i)

lemma head_cover (h : Least p t (value 7) w) (b : Bool) (i : Player) :
    fails t p b (ports p i) = value 7 := by
  have he : winMass t (!b) p = value 7 := by cases b;exact h.balancedH;exact h.balancedT
  rw [←he]
  unfold fails winMass avg
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  dsimp only
  have h0 : 0 ≤ win t (!b) z := Finset.prod_nonneg fun _ _ => (face_range _ _).1
  rcases h0.eq_or_lt with hw|hw
  · rw [←hw,mul_zero]
  obtain ⟨x,hx⟩ := h.winning b
  have hu : ∃ a ∈ ports p i, z a ≠ b := by
    cases b
    · obtain ⟨a,ha,hi,hz',_⟩ := Wins.hit (x:=z) ⟨hz,hw⟩ hx h.admissible i
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,by simp [hz']⟩
    · obtain ⟨a,ha,hi,_,hz'⟩ := Wins.hit hx (y:=z) ⟨hz,hw⟩ h.admissible i
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,hi⟩,by simp [hz']⟩
  obtain ⟨a,ha,hz'⟩ := hu
  have hf : stamp b (ports p i) z=0 := Finset.prod_eq_zero ha (by simp [lamp,hz'])
  rw [hf,sub_zero,one_mul]

theorem weight_upper (h : Least p t (value 7) w) {i : Player}
    (hf : ∀ a ∈ ports p i, Forces t p a b) :
    weight p b i ≤ side w b := by
  have hu := uncoloured (L:=ports p i) h (Finset.filter_subset _ _) hf
  rw [head_cover h] at hu
  apply le_of_mul_le_mul_right _ (lt_trans (by norm_num [Vlo] : (0:ℝ)<Vlo) lower_numeric)
  unfold weight
  linarith only [hu]

theorem weight_strict (h : Least p t (value 7) w) {i : Player}
    (hf : ∀ a ∈ ports p i, Forces t p a b) (hc : 1 < (ports p i).card) :
    weight p b i < side w b := by
  have hu := uncoloured_strict (L:=ports p i) h (Finset.filter_subset _ _) hf hc
  rw [head_cover h] at hu
  apply lt_of_mul_lt_mul_right _ (lt_trans (by norm_num [Vlo] : (0:ℝ)<Vlo) lower_numeric).le
  unfold weight
  linarith only [hu]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Wire
