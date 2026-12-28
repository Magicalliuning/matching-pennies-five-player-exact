import Reconnect
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality
noncomputable section
variable {p q : Bias} {t : Tab} {w : ℝ} {F G H : Local 7} {d : Axis} {b : Bool} {S : Team}

/-- Fix all the internal signals of S. Integrate only the exterior
signals. The resulting seven rows still each use their own input. -/
def screen (t : Tab) (p : Bias) (b : Bool) (S : Team) : Local 7 := fun i z =>
  avg p (fun y => person t b i (patch (internal S) y z))

lemma screen_valid (t : Tab) (p : Bias) (b : Bool) (S : Team) :
    Valid (screen t p b S) := by
  constructor
  · intro i z
    refine ⟨avg_nonneg (fun _ => (face_range _ _).1) _,?_⟩
    exact (avg_mono p (fun _ => (face_range _ _).2)).trans_eq (avg_one p)
  · intro i x y he
    unfold screen
    congr 1
    funext z
    unfold person output
    congr 2
    funext a
    simp only [patch,he a.val a.property]

lemma screen_compl (t : Tab) (p : Bias) (b : Bool) (S : Team) :
    opposite (screen t p b S)=screen t p (!b) S := by
  funext i z
  unfold opposite screen
  rw [←avg_compl]
  congr 1
  funext x
  cases b <;> simp [person,face]

lemma raw_screen (t : Tab) (p : Bias) (b : Bool) (S : Team) :
    joint p S (screen t p b S)=avg p (raw t b S) := by
  rw [←patch_avg (internal S) p (raw t b S),avg_comm p]
  unfold joint
  congr 1
  funext z
  exact (subset_indep p S S (Finset.Subset.refl _)
    (fun i y => person t b i (patch (internal S) y z))
    (fun i _ x y he => by dsimp only [person]; rw [output_ext he])).symm

theorem screen_guard (t : Tab) (p q : Bias) (b : Bool) (d : Axis)
    (hF : Valid F) (hG : Valid G) (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hu : ∀ i ∈ d.valᶜ, ∀ x, F i x*marginal q G i ≤ screen t p b d.valᶜ i x) :
    (avg p (raw t (!b) d.valᶜ)-value 7)*(joint p d.valᶜ F*joint q d.valᶜ G) ≤
      value 7 * avg p (raw t (!b) d.valᶜ) := by
  have hh := Extra.network_cost hF hG (screen_valid t p b d.valᶜ) p q d hg hu
  rwa [screen_compl,raw_screen] at hh

theorem Forces.network (h : Forces t p d b) (hl : d ∈ live p)
    (ht : Least p t (value 7) w)
    (hF : Valid F) (hG : Valid G) (hg : ∀ i ∈ d.valᶜ, Monotone (G i))
    (hu : ∀ i ∈ d.valᶜ, ∀ x, F i x*marginal q G i ≤ screen t p b d.valᶜ i x) :
    side w b * (joint p d.valᶜ F*joint q d.valᶜ G) ≤ value 7 := by
  have hh := screen_guard t p q b d hF hG hg hu
  have he := h.cost hl ht
  have hx : 0 < avg p (raw t (!b) d.valᶜ) :=
    pos_of_mul_pos_right ((lt_trans (by norm_num [Vlo]) lower_numeric).trans_eq he.symm)
      (by rw [←side_inv];exact (side_pos ht.weight _).le)
  apply le_of_mul_le_mul_right _ hx
  linarith only [hh,congrArg (fun x => x*(joint p d.valᶜ F*joint q d.valᶜ G)) he]

def clipped (x y : ℝ) := if y ≤ x then (1:ℝ) else x/y

lemma clipped_range {x y : ℝ} (hx : 0 ≤ x) : clipped x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold clipped
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · next h =>
    have h0 := not_le.mp h
    exact ⟨div_nonneg hx (hx.trans h0.le),(div_le_one (hx.trans_lt h0)).mpr h0.le⟩

lemma clip_mul {x y : ℝ} (hx : 0 ≤ x) : clipped x y*y ≤ x := by
  unfold clipped
  split
  · next h => rwa [one_mul]
  · next h => rw [div_mul_cancel₀ _ (hx.trans_lt (not_le.mp h)).ne']

def boosted (H : Local 7) (a : Player → ℝ) : Local 7 := fun i x => clipped (H i x) (a i)

lemma boosted_valid (hH : Valid H) (a : Player → ℝ) : Valid (boosted H a) :=
  ⟨fun i x => clipped_range (hH.bound i x).1,
    fun i x y he => by unfold boosted;rw [hH.seen i x y he]⟩

theorem boost_guard (t : Tab) (p q : Bias) (b : Bool) (d : Axis)
    (hG : Valid G) (hg : ∀ i ∈ d.valᶜ, Monotone (G i)) :
    (avg p (raw t (!b) d.valᶜ)-value 7)*
      (joint p d.valᶜ (boosted (screen t p b d.valᶜ) (marginal q G)) * joint q d.valᶜ G) ≤
      value 7 * avg p (raw t (!b) d.valᶜ) := by
  have hH := screen_valid t p b d.valᶜ
  exact screen_guard t p q b d (boosted_valid hH _) hG hg
    (fun i _ x => clip_mul (hH.bound i x).1)

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
