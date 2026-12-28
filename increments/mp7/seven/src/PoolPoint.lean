import PoolDual
namespace OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
open BinaryReduction BinaryReduction.Rigidity BinaryReduction.Optimality Wire Extra
noncomputable section

variable {p : Bias} {t : Tab} {b : Bool} {S : Team} {g : Kernel} {F G : Kernel}

def best (r : ℝ) (F G : Kernel) : Kernel :=
  fun z => max (r^2*F z) ((1-r)^2*G z)

def test (r : ℝ) (F G : Kernel) : Gate :=
  fun z => if (1-r)^2*G z ≤ r^2*F z then 1 else 0

lemma best_eq (p : Bias) (F G : Kernel) (r : ℝ) :
    avg p (best r F G) =
      r^2*good p F (test r F G)+(1-r)^2*bad p G (test r F G) := by
  unfold good bad
  rw [←avg_law]
  apply congrArg (avg p)
  funext z
  unfold best test
  split
  · next h => simp [max_eq_left h]
  · next h => simp [max_eq_right (le_of_not_ge h)]

theorem four (p : Bias) (t : Tab) (b : Bool) (hS : S.card=4) :
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      avg p (best r (block t p b S) (block t p (!b) S)) ≤ value 7 := by
  obtain ⟨j,hj⟩ := triangle_of_card (show Sᶜ.card=3 by rw [Finset.card_compl,hS];rfl)
  have he : S=j.teamᶜ := by rw [←hj,compl_compl]
  rw [he]
  obtain ⟨r,hr,h⟩ := price_weight (fun x => (block_range t p b j.teamᶜ x).1)
    (fun x => (block_range t p (!b) j.teamᶜ x).1) (p:=p)
    (le_trans (by norm_num [Vlo] : 0≤Vlo) lower_numeric.le)
    (fun f => harmonic j t b f p)
  exact ⟨r,hr,by rw [best_eq];apply h⟩

theorem four_local (p : Bias) (t : Tab) (b : Bool) (hS : S.card=4) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ g : Kernel, (∀ z, g z ∈ Set.Icc (0:ℝ) 1) →
      Uses (internal S)ᶜ g →
      r^2*Soft.pay t p b S g+(1-r)^2*Soft.pay t p (!b) S (fun z => 1-g z) ≤ value 7 := by
  obtain ⟨r,hr,h⟩ := four p t b hS
  refine ⟨r,hr,?_⟩
  intro g hg hu
  have hu' : Uses (internal S)ᶜ (fun z => 1-g z) := by
    intro x y he;dsimp only;rw [hu _ _ he]
  rw [←unpatch hu,←unpatch hu',earn,earn,←avg_law]
  apply le_trans _ h
  apply avg_mono
  intro z
  let A := r^2*block t p b S z
  let B := (1-r)^2*block t p (!b) S z
  have h1 := mul_le_mul_of_nonneg_left (le_max_left A B) (hg z).1
  have h2 := mul_le_mul_of_nonneg_left (le_max_right A B) (sub_nonneg.mpr (hg z).2)
  unfold A B at h1 h2
  unfold best
  linarith only [h1,h2]

end
end OMA.S_matching_pennies_pairwise_shared_dice.Seven.Pool
