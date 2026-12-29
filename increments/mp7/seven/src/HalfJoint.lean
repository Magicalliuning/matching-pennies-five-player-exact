import HalfTwo

namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Tilt
open Overlap (Low)
noncomputable section
variable {p : Bias} {t : Tab} {i j k : Player} {s : Bool} {S T : Team}

lemma single_impact (t : Tab) (p : Bias) (i j : Player) (s : Bool) :
    cylinder t p i (!s) {j} =
      impact p t i j+(1-prob (p (spoke i j)) s)*cylinder t p i (!s) ∅ := by
  have he := singleton_total t p i j s
  rw [single_cylinder,single_cylinder] at he
  rw [single_cylinder]
  cases s <;> simp only [impact,prob,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at he ⊢ <;>
    linarith only [he,congrArg (fun x => (p (spoke i j):ℝ)*x) he]

lemma miss (ht : Admissible t) (hj : j∈nbrs i) (hk : k∈nbrs i) (hne : j≠k) (p : Bias) (s : Bool) :
    (1-prob (p (spoke i j)) s)*(cylinder t p i (!s) ∅-cylinder t p i (!s) {k}) ≤
    cylinder t p i (!s) {j} - cylinder t p i (!s) {j,k} := by
  let d := spoke i j
  let e := spoke i k
  let f := fun z => person t (!s) i z*(1-lamp e (!s) z)
  have hed : e≠d := fun h => hne (spoke_unique hj hk h.symm)
  have he : cylinder t p i (!s) ∅-cylinder t p i (!s) {k}=avg p f := by
    unfold cylinder
    rw [←avg_sub]
    congr 1
    funext z
    simp [event,f,person,e];ring
  have h1 : cylinder t p i (!s) {j}-cylinder t p i (!s) {j,k}=
      avg p (fun z => lamp d (!s) z*f z) := by
    unfold cylinder
    rw [←avg_sub]
    congr 1
    funext z
    simp [event,f,person,d,e,hne];ring
  rw [he,h1,pin_mass_eq,inv_prob]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (prob_range _ _).2)
  rw [←Extra.update_pin]
  apply avg_mono
  intro z
  have hu : Towards (!s) z (Function.update z d (!s)) := by
    intro a ha
    by_cases heq : a=d <;> simp [heq,ha]
  have hv : lamp e (!s) (Function.update z d (!s))=lamp e (!s) z := by
    simp [lamp,hed]
  unfold f
  rw [hv]
  exact mul_le_mul_of_nonneg_right (hu.on_row ht i) (sub_nonneg.mpr (lamp_range _ _ _).2)

theorem two_impact (h : Low t p i) (ht : Admissible t) (hS : S⊆nbrs i)
    (hj : j∈S) (hk : k∈S) (hne : j≠k) (s : Bool) (T : Team) :
    cylinder t p i (!s) S ≤
      (1-prob (p (spoke i j)) s)*(1-prob (p (spoke i k)) s)*(1-cylinder t p i s T)+
      (1+(1-prob (p (spoke i j)) s))/8 := by
  have hm := miss ht (hS hj) (hS hk) hne p s
  have hc := cyl_mono t p i (!s) (show ({j,k}:Team)⊆S by simp [Finset.insert_subset_iff,hj,hk])
  rw [single_impact t p i j s] at hm
  have hl := mass_bound h (Finset.singleton_subset_iff.mpr (hS hk))
    (Finset.mem_singleton_self _) s T
  linarith only [hc,hm,h j (hS hj),mul_le_mul_of_nonneg_left hl
    (sub_nonneg.mpr (prob_range (p (spoke i j)) s).2)]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Half
