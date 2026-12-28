import ExtraTrade
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section

lemma pin_anti {g : Kernel} (hg : Antitone g) (p : Bias) (d : Axis) :
    avg (pin p d true) g ≤ avg (pin p d false) g := by
  rw [←Extra.update_pin,←Extra.update_pin]
  apply avg_mono
  intro x
  apply hg
  intro e
  by_cases h : e=d
  · simp [h]
  · simp [h]

lemma positive_pair {f g : Kernel} (hf : Antitone f) (hg : Antitone g) (p : Bias) :
    avg p f * avg p g ≤ avg p (fun z => f z * g z) := by
  by_cases he : live p = ∅
  · obtain ⟨z,hz⟩ := pure_law he
    rw [hz,hz,hz]
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have ha := positive_pair hf hg (pin p d false)
  have hb := positive_pair hf hg (pin p d true)
  rw [avg_split p d f,avg_split p d g,avg_split p d (fun z => f z*g z)]
  have h0 := (p d).property.1
  have h1 := sub_nonneg.mpr (p d).property.2
  linarith only [mul_le_mul_of_nonneg_left ha h1,mul_le_mul_of_nonneg_left hb h0,
    mul_nonneg (mul_nonneg h0 h1)
      (mul_nonneg (sub_nonneg.mpr (pin_anti hf p d)) (sub_nonneg.mpr (pin_anti hg p d)))]
termination_by (live p).card
decreasing_by all_goals exact pin_live hd _

theorem positive_group (p : Bias) (S : Team) (F : Local 7) (h : ∀ i ∈ S, Antitone (F i))
    (hn : ∀ i ∈ S, ∀ x, 0 ≤ F i x) :
    ∏ i ∈ S, avg p (F i) ≤ avg p (fun z => ∏ i ∈ S, F i z) := by
  induction S using Finset.induction_on with
  | empty => simp [avg_one]
  | @insert i S hi ih =>
    have hu := Finset.mem_insert_self i S
    have hs := fun j (hj : j ∈ S) => h j (Finset.mem_insert_of_mem hj)
    have hm := fun j (hj : j ∈ S) => hn j (Finset.mem_insert_of_mem hj)
    have ha : Antitone (fun z => ∏ j ∈ S, F j z) := by
      intro z y hy
      exact Finset.prod_le_prod (fun j hj => hm j hj y) fun j hj => hs j hj hy
    simp only [Finset.prod_insert hi]
    exact (mul_le_mul_of_nonneg_left (ih hs hm) (avg_nonneg (hn i hu) p)).trans
      (positive_pair (h i hu) ha p)

def joint (p : Bias) (S : Team) (F : Local 7) :=
  avg p (fun z => ∏ i ∈ S, F i z)
def marginal (p : Bias) (F : Local 7) (i : Player) := avg p (F i)
def opposite (F : Local 7) : Local 7 := fun i x => 1-F i x

lemma valid_opposite {F : Local 7} (h : Valid F) : Valid (opposite F) :=
  ⟨fun i x => ⟨sub_nonneg.mpr (h.bound i x).2,sub_le_self _ (h.bound i x).1⟩,
    fun i x y he => by unfold opposite;rw [h.seen i x y he]⟩

lemma joint_nn {F : Local 7} (h : Valid F) (p : Bias) (S : Team) : 0 ≤ joint p S F :=
  avg_nonneg (fun _ => Finset.prod_nonneg (fun i _ => (h.bound i _).1)) _

lemma joint_mono {F G : Local 7} (hF : Valid F) (p : Bias) (S : Team)
    (h : ∀ i ∈ S, ∀ z, F i z ≤ G i z) : joint p S F ≤ joint p S G :=
  avg_mono p (fun z => Finset.prod_le_prod (fun i _ => (hF.bound i _).1) (fun i hi => h i hi z))

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
