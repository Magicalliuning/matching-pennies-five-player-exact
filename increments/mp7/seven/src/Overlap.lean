import NoPath

/-! A large product of two cylinder ratios at a common signal
forces large pivotal mass on that same signal. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wedge
noncomputable section

def impact (p : Bias) (t : Tab) (i j : Player) :=
  let d := spoke i j
  (p d:ℝ)*(1-(p d:ℝ))*(1-stubborn t p i d true-stubborn t p i d false)

def Lead (p : Bias) (t : Tab) (i j : Player) : Prop :=
  i ≠ j ∧ 1/8 < impact p t i j

lemma as_cost (p : Bias) {t : Tab} (ht : Admissible t) (i j : Player) :
    impact p t i j = (sig p ht i (spoke i j) true).cost := rfl

namespace Overlap
variable {t : Tab} {p : Bias} {i j : Player} {S T : Team}

def slice (t : Tab) (i j : Player) (b : Bool) (S : Team) (z : Roll) :=
  reply t i (spoke i j) b b z * beam i b (S.erase j) z

lemma slice_ignore (t : Tab) (b : Bool) (hS : S ⊆ nbrs i) (hj : j ∈ S) :
    Uses ({spoke i j} : Finset Axis)ᶜ (slice t i j b S) := by
  intro x y he
  have ha : Function.update x (spoke i j) b = Function.update y (spoke i j) b := by
    funext d
    by_cases hd : d=spoke i j
    · simp [hd]
    · simp [hd,he d (by simp [hd])]
  have hb : beam i b (S.erase j) x = beam i b (S.erase j) y := by
    apply beam_uses
    intro d hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hk
    apply he
    simp only [Finset.mem_compl,Finset.mem_singleton]
    exact fun hh => hn (spoke_unique (hS hk) (hS hj) hh)
  unfold slice reply
  rw [ha,hb]

lemma leg (p : Bias) (t : Tab) (b : Bool) (hS : S ⊆ nbrs i) (hj : j ∈ S) :
    cylinder t p i b S = prob (p (spoke i j)) b * avg p (slice t i j b S) := by
  have he : event t i b S = fun z => lamp (spoke i j) b z * slice t i j b S z := by
    funext z
    unfold event slice beam
    rw [←Finset.mul_prod_erase S _ hj]
    by_cases hh : z (spoke i j)=b
    · have hu : Function.update z (spoke i j) b=z := by
        rw [←hh,Function.update_eq_self]
      simp only [reply,hu]
      ring
    · simp [lamp,hh]
  rw [cylinder,he,(lamp_uses _ _).indep (slice_ignore t b hS hj)
    (Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_compl.mp h') h)),lamp_mass]

lemma leg_mass (p : Bias) (i : Player) (b : Bool) (hj : j ∈ S) :
    comparison p i b S = prob (p (spoke i j)) b * comparison p i b (S.erase j) :=
  (Finset.mul_prod_erase S _ hj).symm

lemma overlap_aux (p : Bias) (ht : Admissible t) (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (hd : Disjoint (S.erase j) (T.erase j)) :
    avg p (slice t i j true S) + avg p (slice t i j false T) ≤
      comparison p i true (S.erase j) + comparison p i false (T.erase j) -
      comparison p i true (S.erase j)*comparison p i false (T.erase j) +
      (1-stubborn t p i (spoke i j) true-stubborn t p i (spoke i j) false) := by
  have hs := (Finset.erase_subset j S).trans hS
  have hu := (Finset.erase_subset j T).trans hT
  rw [←beam_mass p _ hs,←beam_mass p _ hu,
    ←(beam_uses _ true _).indep (beam_uses _ false _) (beams_disjoint hs hu hd)]
  unfold stubborn
  rw [←avg_add,←avg_add,←avg_sub,←avg_one p,←avg_sub,←avg_sub,←avg_add]
  apply avg_mono
  intro z
  let d := spoke i j
  let X := (output t i (Function.update z d true):ℝ)
  let Y := (output t i (Function.update z d false):ℝ)
  let A := beam i true (S.erase j) z
  let B := beam i false (T.erase j) z
  have he : Y ≤ X := reply_order ht i d true z
  have hA := beam_range i true (S.erase j) z
  have hB := beam_range i false (T.erase j) z
  have hY : Y ∈ Set.Icc (0:ℝ) 1 := (output _ _ _).property
  change X*A+(1-Y)*B ≤ A+B-A*B+(1-Y-(1-X))
  exact le_trans (show X*A+(1-Y)*B ≤ Y*A+(1-Y)*B+(1-Y-(1-X)) by
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hA.2)])
    (add_le_add (beam_union_point hA hB hY) le_rfl)

lemma overlap (p : Bias) (ht : Admissible t) (hS : S ⊆ nbrs i) (hT : T ⊆ nbrs i)
    (hs : j ∈ S) (hu : j ∈ T) (hd : Disjoint (S.erase j) (T.erase j)) :
    let q := (p (spoke i j):ℝ)
    comparison p i true S * comparison p i false T -
      (1-q)*(comparison p i true S-cylinder t p i true S) -
      q*(comparison p i false T-cylinder t p i false T) ≤ impact p t i j := by
  rw [leg_mass p i true hs,leg_mass p i false hu,leg p t _ hS hs,leg p t _ hT hu]
  have h0 := mul_nonneg (p (spoke i j)).property.1 (sub_nonneg.mpr (p (spoke i j)).property.2)
  have he := mul_le_mul_of_nonneg_left (overlap_aux p ht hS hT hd) h0
  simp only [impact,prob,Bool.false_eq_true,↓reduceIte]
  linarith only [he]

end Overlap
end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven
