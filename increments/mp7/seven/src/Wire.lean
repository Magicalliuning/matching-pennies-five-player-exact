import Filters

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

namespace Wire
abbrev Batch := Finset Axis
def stamp (b : Bool) (L : Batch) : Kernel := fun z => ∏ a ∈ L, lamp a b z
def probSet (p : Bias) (b : Bool) (L : Batch) := ∏ a ∈ L, prob (p a) b
def star (i : Player) : Batch := Finset.univ.filter fun d : Axis => i ∈ d.val
def network : Local 7 := fun i => stamp true (star i)
def total (q : Bias) := ∏ d, (q d:ℝ)
def rate (q : Bias) (i : Player) := ∏ d ∈ star i, (q d:ℝ)

variable {p q : Bias} {t : Tab} {d : Axis} {i : Player} {w : ℝ}
    {b : Bool} {L : Batch} {S : Team}

lemma stamp_valid (b : Bool) (L : Batch) (z : Roll) :
    stamp b L z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (lamp_range _ _ _).1),
    Finset.prod_le_one (fun _ _ => (lamp_range _ _ _).1) (fun _ _ => (lamp_range _ _ _).2)⟩

lemma stamp_read (b : Bool) (L : Batch) : Uses L (stamp b L) := by
  intro x y he
  exact Finset.prod_congr rfl fun a ha => by unfold lamp;rw [he a ha]

lemma stamp_avg (p : Bias) (b : Bool) (L : Batch) : avg p (stamp b L) = probSet p b L := by
  induction L using Finset.induction_on with
  | empty => rw [show stamp b ∅=fun _ => 1 by funext z;simp [stamp],avg_one];simp [probSet]
  | @insert a L ha ih =>
    have he : stamp b (insert a L) = fun z => lamp a b z * stamp b L z := by
      funext z;unfold stamp;rw [Finset.prod_insert ha]
    rw [he,(lamp_uses a b).indep (stamp_read b L) (by simp [ha]),lamp_mass,ih]
    unfold probSet
    rw [Finset.prod_insert ha]

lemma probSet_live (h : L ⊆ live p) (b : Bool) : 0 < probSet p b L :=
  Finset.prod_pos (fun _ ha => (prob_live (h ha) b).1)

lemma probSet_le (p : Bias) (b : Bool) (L : Batch) : probSet p b L ≤ 1 :=
  Finset.prod_le_one (fun _ _ => prob_nonneg _ _) (fun _ _ => (prob_range _ _).2)

lemma acts (b : Bool) (K : Player → Batch)
    (hk : ∀ i ∈ S, K i ⊆ extAt S i) :
    Filters S (fun i => stamp b (if i ∈ S then K i else ∅)) := by
  constructor
  · constructor
    · exact fun _ _ => stamp_valid _ _ _
    · intro i x y he
      apply stamp_read
      intro a ha
      by_cases hi : i ∈ S
      · rw [if_pos hi] at ha
        exact he a (Finset.mem_filter.mp (hk i hi ha)).2.1
      · simp [hi] at ha
  · intro i hi
    rw [if_pos hi]
    exact (stamp_read _ _).weaken (hk i hi)

lemma network_valid : Valid network := by
  refine ⟨fun _ _ => stamp_valid _ _ _,?_⟩
  intro i z y he
  apply stamp_read
  exact fun a ha => he a (Finset.mem_filter.mp ha).2

lemma network_mono (i : Player) : Monotone (network i) := by
  intro x y he
  unfold network stamp
  refine Finset.prod_le_prod (fun _ _ => (lamp_range _ _ _).1) ?_
  intro a _
  have h := he a
  cases hx : x a <;> cases hy : y a <;> simp [lamp,hx,hy] at h ⊢
  exact False.elim ((by decide : ¬ true ≤ false) h)

lemma marginal_rate (q : Bias) (i : Player) : marginal q network i = rate q i :=
  stamp_avg q true (star i)

lemma total_joint (q : Bias) (S : Team) : total q ≤ joint q S network := by
  change probSet q true Finset.univ ≤ _
  rw [←stamp_avg]
  apply avg_mono
  intro z
  by_cases hh : ∀ a, z a=true
  · have he (L : Batch) : stamp true L z=1 :=
      Finset.prod_eq_one fun a _ => by simp [lamp,hh]
    simp only [he,network,Finset.prod_const_one,le_refl]
  · push Not at hh
    obtain ⟨a,ha⟩ := hh
    have h0 : stamp true Finset.univ z=0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (by simp [lamp,ha])
    rw [h0]
    exact Finset.prod_nonneg fun _ _ => (network_valid.bound _ _).1

lemma portion_full (ht : Least p t (value 7) w) (hd : Forces t p d b)
    (K : Player → Batch) (hu : ∀ i ∈ d.valᶜ, ∀ a ∈ K i, Forces t p a b) :
    portionWin t p d b (fun i => stamp b (if i ∈ d.valᶜ then K i else ∅)) = value 7 := by
  have he : winMass t b p=value 7 := by cases b;exact ht.balancedT;exact ht.balancedH
  rw [←he]
  unfold portionWin winMass avg
  apply Finset.sum_congr rfl
  intro z _
  rcases (mass_good p z).eq_or_lt with hz|hz
  · rw [←hz,zero_mul,zero_mul]
  dsimp only
  have h0 : 0 ≤ win t b z := Finset.prod_nonneg fun _ _ => (face_range _ _).1
  rcases h0.eq_or_lt with hw|hw
  · rw [←hw,zero_mul]
  have hs : Wins t p b z := ⟨hz,hw⟩
  have hx : (∏ i ∈ d.valᶜ, stamp b (if i ∈ d.valᶜ then K i else ∅) z) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [if_pos hi]
    exact Finset.prod_eq_one fun a ha => by simp [lamp,hu i hi a ha z hs]
  rw [hx]
  simp [lamp,hd z hs]

theorem selected_budget (ht : Least p t (value 7) w) (hl : d ∈ live p) (hd : Forces t p d b)
    (K : Player → Batch) (hk : ∀ i ∈ d.valᶜ, K i ⊆ extAt d.valᶜ i)
    (hu : ∀ i ∈ d.valᶜ, ∀ a ∈ K i, Forces t p a b)
    (hq : ∀ i ∈ d.valᶜ, rate q i ≤ probSet p b (K i)) :
    side w b * total q ≤ prob (p d) b * (∏ i ∈ d.valᶜ, probSet p b (K i)) := by
  let R : Local 7 := fun i => stamp b (if i ∈ d.valᶜ then K i else ∅)
  have he (i) (hi : i ∈ d.valᶜ) : marginal p R i=probSet p b (K i) := by
    unfold marginal R
    rw [if_pos hi,stamp_avg]
  have hg : ∀ i ∈ d.valᶜ, marginal q network i ≤ marginal p R i := by
    intro i hi
    rw [marginal_rate,he i hi]
    exact hq i hi
  have h0 := (acts b K hk).forced ht hl hd network_valid (fun i _ => network_mono i) hg
  rw [portion_full ht hd K hu,Finset.prod_congr rfl he] at h0
  have hv : 0 < value 7 := lt_trans (by norm_num [Vlo]) lower_numeric
  apply le_of_mul_le_mul_left _ hv
  linarith only [h0,mul_le_mul_of_nonneg_left (total_joint q d.valᶜ)
    (mul_nonneg (side_pos ht.weight b).le hv.le)]

end Wire
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
