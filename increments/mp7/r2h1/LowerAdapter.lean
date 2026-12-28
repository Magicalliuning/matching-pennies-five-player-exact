import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr


/- OMA declarations by @cenyejinxi (Apache-2.0), with narrower imports and no open theorem.
   The H1 target is extracted from the proposed R2 at 511888262caa74d43a04f03cb92c11d5bae9518d. -/
namespace OMA.S_matching_pennies_pairwise_shared_dice

open MeasureTheory

/-- The dice: one for each unordered pair `{i, j}` of distinct players `i j : Fin n`. -/
abbrev Die (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

/-- The dice seen by player `i`: those of the pairs containing `i` (there are `n - 1`). -/
abbrev SeenDie (n : ℕ) (i : Fin n) : Type := {d : Die n // i ∈ d.1}

/-- The joint law of the dice: independent, each uniform on `[0, 1]`. -/
noncomputable def diceLaw (n : ℕ) : Measure (Die n → unitInterval) :=
  Measure.pi fun _ => volume

/-- A strategy profile: player `i` says Heads with probability `f i r` when the dice it sees
show `r`, and Tails otherwise. -/
abbrev Profile (n : ℕ) : Type := (i : Fin n) → (SeenDie n i → unitInterval) → unitInterval

/-- The probability that every player says Heads: `E ∏ i, f_i`. -/
noncomputable def probAllHeads {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, ((f i fun d => u d.1 : unitInterval) : ℝ) ∂diceLaw n

/-- The probability that every player says Tails: `E ∏ i, (1 - f_i)`. -/
noncomputable def probAllTails {n : ℕ} (f : Profile n) : ℝ :=
  ∫ u, ∏ i, (1 - ((f i fun d => u d.1 : unitInterval) : ℝ)) ∂diceLaw n

/-- The value `v_n` of the game: the supremum, over all profiles of measurable strategies, of the
winning probability `min (E ∏ f_i) (E ∏ (1 - f_i))` against a Devil who knows the profile. -/
noncomputable def value (n : ℕ) : ℝ :=
  sSup {w | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧ w = min (probAllHeads f) (probAllTails f)}

/-- The values `min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)` for `a, p ∈ [0, 1]`: the winning
probabilities of one group of three and `m` pairs. -/
def groupPairsValues (m : ℕ) : Set ℝ :=
  {w | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1,
    w = min ((1 - a) ^ 3 * p ^ m) ((3 * a ^ 2 - 2 * a ^ 3) * (1 - p) ^ m)}

end OMA.S_matching_pennies_pairwise_shared_dice

namespace OMA.R_matching_pennies_pairwise_shared_dice_R2
open OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 5 ≤ n →
    value n ∈ upperBounds (groupPairsValues ((n-3)/2))

end OMA.R_matching_pennies_pairwise_shared_dice_R2


/-!
# Realizing a triangle and disjoint pairs

Credit: @Magicalliuning. Adapted with AI assistance from Construction.lean
in https://github.com/Magicalliuning/matching-pennies-five-player-exact .
This formalizes the attainable lower bound for the refined benchmark proposed
by @cole-dav, following the game of Brice, Henzinger and Thejaswini
(arXiv:2601.18303) and the problem statement by @cenyejinxi.
The upper bound is separate.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice
open MeasureTheory

/-! ## The triangle and the disjoint pairs as actual dice in the statement -/

variable {n m : ℕ}

/-- Three distinct dice, disjoint from the pair dice. The condition on vertices
lets each of the three exceptional players see at least two triangle dice. -/
structure Blocks (n m : ℕ) where
  A : Die n
  B : Die n
  C : Die n
  P : Finset (Die n)
  hAB : A ≠ B
  hAC : A ≠ C
  hBC : B ≠ C
  hA : A ∉ P
  hB : B ∉ P
  hC : C ∉ P
  hcard : P.card = m
  cover : ∀ i : Fin n, (∃ d ∈ P, i ∈ d.val) ∨
    (i ∈ A.val ∧ i ∈ B.val) ∨ (i ∈ B.val ∧ i ∈ C.val) ∨ (i ∈ A.val ∧ i ∈ C.val)

abbrev Player (m : ℕ) := Fin 3 ⊕ (Fin m × Bool)

private def link (e : Player m ≃ Fin n) (x y : Player m) (h : x ≠ y) : Die n :=
  ⟨{e x, e y}, Finset.card_pair (e.injective.ne h)⟩

private lemma mem_link (e : Player m ≃ Fin n) (z x y : Player m) (h : x ≠ y) :
    e z ∈ (link e x y h).val ↔ z = x ∨ z = y := by
  simp [link]

theorem blocks_exist (hn : n = 3 + 2*m) : Nonempty (Blocks n m) := by
  let e : Player m ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp [Player, hn, Nat.mul_comm])
  let u : Player m := Sum.inl 0
  let v : Player m := Sum.inl 1
  let w : Player m := Sum.inl 2
  let A := link e u v (by simp [u,v])
  let B := link e v w (by simp [v,w])
  let C := link e w u (by simp [w,u])
  let D := fun k : Fin m => link e (Sum.inr (k,false)) (Sum.inr (k,true)) (by simp)
  have hD : Function.Injective D := by
    intro k l h
    have hmem : e (Sum.inr (k,false)) ∈ (D k).val := by simp [D, mem_link]
    rw [h] at hmem
    simpa [D, mem_link] using hmem
  let P := Finset.univ.image D
  have noLeft (a : Fin 3) (d : Die n) (hd : e (Sum.inl a) ∈ d.val) : d ∉ P := by
    intro hin
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hin
    simp [D,mem_link] at hd
  have hAB : A ≠ B := by
    intro h
    have t : e u ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [B,mem_link,u,v,w] at t
  have hAC : A ≠ C := by
    intro h
    have t : e v ∈ A.val := by simp [A,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  have hBC : B ≠ C := by
    intro h
    have t : e v ∈ B.val := by simp [B,mem_link]
    rw [h] at t
    simp [C,mem_link,u,v,w] at t
  refine ⟨⟨A,B,C,P,hAB,hAC,hBC,
    noLeft 0 A (by simp [A,mem_link,u]),
    noLeft 1 B (by simp [B,mem_link,v]),
    noLeft 2 C (by simp [C,mem_link,w]),
    by simp [P, Finset.card_image_of_injective _ hD], ?_⟩⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases j with z | ⟨k,b⟩
  · right
    fin_cases z <;> simp [A,B,C,mem_link,u,v,w]
  · left
    refine ⟨D k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
    cases b <;> simp [D,mem_link]

namespace Blocks

variable (b : Blocks n m)

def box (X Y Z W : Set unitInterval) : Set (Die n → unitInterval) :=
  {u | u b.A ∈ X ∧ u b.B ∈ Y ∧ u b.C ∈ Z ∧ ∀ d ∈ b.P, u d ∈ W}

lemma box_meas {X Y Z W : Set unitInterval} (hx : MeasurableSet X)
    (hy : MeasurableSet Y) (hz : MeasurableSet Z) (hw : MeasurableSet W) :
    MeasurableSet (b.box X Y Z W) := by
  exact (hx.preimage (measurable_pi_apply b.A)).inter
    ((hy.preimage (measurable_pi_apply b.B)).inter
      ((hz.preimage (measurable_pi_apply b.C)).inter
        (MeasurableSet.pi b.P.countable_toSet (fun _ _ => hw))))

lemma box_prob (X Y Z W : Set unitInterval) :
    (diceLaw n).real (b.box X Y Z W) =
      volume.real X * (volume.real Y * (volume.real Z * volume.real W ^ m)) := by
  let s := insert b.A (insert b.B (insert b.C b.P))
  let f : Die n → Set unitInterval :=
    fun d => if d = b.A then X else if d = b.B then Y else if d = b.C then Z else W
  have h : ∀ d ∈ b.P, f d = W := by
    intro d hd
    have h1 : d ≠ b.A := by rintro rfl; exact b.hA hd
    have h2 : d ≠ b.B := by rintro rfl; exact b.hB hd
    have h3 : d ≠ b.C := by rintro rfl; exact b.hC hd
    simp [f,h1,h2,h3]
  have heq : b.box X Y Z W = (s : Set (Die n)).pi f := by
    ext u
    simp only [box,Set.mem_ofPred_eq,Set.mem_pi,Finset.mem_coe,s,Finset.forall_mem_insert]
    rw [show f b.A = X by simp [f],show f b.B = Y by simp [f,b.hAB.symm],
      show f b.C = Z by simp [f,b.hAC.symm,b.hBC.symm]]
    have he : (∀ d ∈ b.P, u d ∈ f d) ↔ (∀ d ∈ b.P, u d ∈ W) := by
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hd
      rw [h d hd]
    rw [he]
  have hp : ∏ d ∈ b.P, (volume.real (f d)) = (volume.real W)^m := by
    calc
      _ = ∏ _d ∈ b.P, volume.real W := by
        apply Finset.prod_congr rfl
        intro d hd
        rw [h d hd]
      _ = _ := by rw [Finset.prod_const,b.hcard]
  rw [heq,measureReal_def]
  unfold diceLaw
  rw [Measure.pi_pi_finset, ENNReal.toReal_prod]
  change ∏ d ∈ s, volume.real (f d) = _
  rw [show s = insert b.A (insert b.B (insert b.C b.P)) from rfl,
      Finset.prod_insert (by simp [b.hAB,b.hAC,b.hA]),
      Finset.prod_insert (by simp [b.hBC,b.hB]),Finset.prod_insert b.hC,hp]
  simp [f,b.hAB.symm,b.hAC.symm,b.hBC.symm]

/-- Only restrictions to incident dice occur here. -/
def accept (x p : unitInterval) (i : Fin n) (r : SeenDie n i → unitInterval) : Prop :=
  ∀ d, ((d.val = b.A ∨ d.val = b.B ∨ d.val = b.C) → r d ≤ x) ∧
    (d.val ∈ b.P → r d ≤ p)

noncomputable def play (x p : unitInterval) : Profile n := by
  classical
  exact fun i r => if b.accept x p i r then 1 else 0

theorem play_meas (x p : unitInterval) (i : Fin n) : Measurable (b.play x p i) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  unfold accept
  simp only [Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun d => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := x)).preimage (measurable_pi_apply d)
  · exact MeasurableSet.iInter fun _ => (measurableSet_Iic (a := p)).preimage (measurable_pi_apply d)

lemma all_heads {x p : unitInterval} {u : Die n → unitInterval}
    (hu : u ∈ b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p)) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 1 := by
  classical
  rcases hu with ⟨hA,hB,hC,hP⟩
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 1
  apply if_pos
  intro d
  constructor
  · intro h
    change u d.val ≤ x
    rcases h with h | h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
    · rw [h]; exact hC
  · exact hP d.val

lemma all_tails {x p : unitInterval} {u : Die n → unitInterval}
    (h : (x < u b.A ∧ x < u b.B) ∨ (x < u b.B ∧ x < u b.C) ∨
      (x < u b.A ∧ x < u b.C)) (hP : ∀ d ∈ b.P, p < u d) (i : Fin n) :
    b.play x p i (fun d => u d.val) = 0 := by
  classical
  change (if b.accept x p i (fun d => u d.val) then (1 : unitInterval) else 0) = 0
  apply if_neg
  intro ha
  have a (t : i ∈ b.A.val) : ¬x < u b.A := not_lt.mpr ((ha ⟨b.A,t⟩).1 (.inl rfl))
  have c (t : i ∈ b.B.val) : ¬x < u b.B := not_lt.mpr ((ha ⟨b.B,t⟩).1 (.inr (.inl rfl)))
  have d (t : i ∈ b.C.val) : ¬x < u b.C := not_lt.mpr ((ha ⟨b.C,t⟩).1 (.inr (.inr rfl)))
  rcases b.cover i with ⟨j,hj,hi⟩ | ⟨ha',hb'⟩ | ⟨hb',hc'⟩ | ⟨ha',hc'⟩
  · exact (not_lt.mpr ((ha ⟨j,hi⟩).2 hj)) (hP j hj)
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => c hb' l.1) (fun l => a ha' l.1))
  · exact h.elim (fun k => c hb' k.2) (fun k => k.elim (fun l => c hb' l.1) (fun l => d hc' l.2))
  · exact h.elim (fun k => a ha' k.1) (fun k => k.elim (fun l => d hc' l.2) (fun l => a ha' l.1))

/-- A common probability estimate for the two colours. -/
lemma integral_lower {g : (Die n → unitInterval) → ℝ}
    (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1)
    {s : Set (Die n → unitInterval)} (hs : MeasurableSet s)
    (h : ∀ u ∈ s, g u = 1) :
    (diceLaw n).real s ≤ ∫ u, g u ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have hgi : Integrable g (diceLaw n) := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hg0 u)]
    exact hg1 u
  rw [← integral_indicator_one hs]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_) hgi
    (Filter.Eventually.of_forall fun u => ?_)
  · by_cases hu : u ∈ s <;> simp [Set.indicator,hu]
  · by_cases hu : u ∈ s
    · simp [Set.indicator,hu,h u hu]
    · simpa [Set.indicator,hu] using hg0 u

lemma meas_eval (x p : unitInterval) (i : Fin n) :
    Measurable (fun u : Die n → unitInterval =>
      (b.play x p i (fun d => u d.val) : ℝ)) :=
  measurable_subtype_coe.comp ((b.play_meas x p i).comp
    (measurable_pi_lambda _ fun d => measurable_pi_apply d.val))

lemma heads_lower (x p : unitInterval) :
    (x:ℝ)^3 * (p:ℝ)^m ≤ probAllHeads (b.play x p) := by
  have h := b.box_meas (measurableSet_Iic (a := x)) (measurableSet_Iic (a := x))
    (measurableSet_Iic (a := x)) (measurableSet_Iic (a := p))
  have hh : (diceLaw n).real (b.box (Set.Iic x) (Set.Iic x) (Set.Iic x) (Set.Iic p))
      ≤ probAllHeads (b.play x p) := by
    unfold probAllHeads
    refine integral_lower (Finset.measurable_prod _ (fun i _ => b.meas_eval x p i)) ?_ ?_ h ?_
    · exact fun u => Finset.prod_nonneg (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
    · exact fun u => Finset.prod_le_one
        (fun i _ => (b.play x p i (fun d => u d.val)).property.1)
        (fun i _ => (b.play x p i (fun d => u d.val)).property.2)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      rw [b.all_heads hu i]
      rfl
  rw [b.box_prob] at hh
  simp only [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal x.property.1,
    ENNReal.toReal_ofReal p.property.1] at hh
  convert hh using 1
  ring

lemma tails_lower (x p : unitInterval) :
    (1-(x:ℝ))^2 * (1+2*(x:ℝ)) * (1-(p:ℝ))^m ≤ probAllTails (b.play x p) := by
  let L := Set.Iic x
  let R := Set.Ioi x
  let Q := Set.Ioi p
  let S := b.box R R Set.univ Q
  let T := b.box L R R Q
  let U := b.box R L R Q
  have hL : MeasurableSet L := measurableSet_Iic
  have hR : MeasurableSet R := measurableSet_Ioi
  have hQ : MeasurableSet Q := measurableSet_Ioi
  have hS : MeasurableSet S := b.box_meas hR hR MeasurableSet.univ hQ
  have hT : MeasurableSet T := b.box_meas hL hR hR hQ
  have hU : MeasurableSet U := b.box_meas hR hL hR hQ
  have hd : Disjoint S (T ∪ U) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨ha,hb,_⟩ (ht | hu)
    · exact (not_lt.mpr (show u b.A ≤ x from ht.1)) ha
    · exact (not_lt.mpr (show u b.B ≤ x from hu.2.1)) hb
  have hd' : Disjoint T U := by
    apply Set.disjoint_left.mpr
    intro u ht hu
    exact (not_lt.mpr (show u b.A ≤ x from ht.1)) hu.1
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  have ht : (diceLaw n).real (S ∪ (T ∪ U)) ≤ probAllTails (b.play x p) := by
    unfold probAllTails
    refine integral_lower (Finset.measurable_prod _
      (fun i _ => measurable_const.sub (b.meas_eval x p i))) ?_ ?_ (hS.union (hT.union hU)) ?_
    · exact fun u => Finset.prod_nonneg (fun i _ =>
        sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
    · exact fun u => Finset.prod_le_one
        (fun i _ => sub_nonneg.mpr (b.play x p i (fun d => u d.val)).property.2)
        (fun i _ => sub_le_self 1 (b.play x p i (fun d => u d.val)).property.1)
    · intro u hu
      apply Finset.prod_eq_one
      intro i _
      have hzero : b.play x p i (fun d => u d.val) = 0 := by
        rcases hu with hs | ht | hu
        · exact b.all_tails (.inl ⟨hs.1,hs.2.1⟩) hs.2.2.2 i
        · exact b.all_tails (.inr (.inl ⟨ht.2.1,ht.2.2.1⟩)) ht.2.2.2 i
        · exact b.all_tails (.inr (.inr ⟨hu.1,hu.2.2.1⟩)) hu.2.2.2 i
      change 1-(b.play x p i (fun d => u d.val) : ℝ) = 1
      rw [hzero]
      change 1-(0:ℝ) = 1
      ring
  rw [measureReal_union hd (hT.union hU), measureReal_union hd' hU] at ht
  unfold S T U L R Q at ht
  rw [b.box_prob,b.box_prob,b.box_prob,probReal_univ] at ht
  simp only [measureReal_def,unitInterval.volume_Iic,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal x.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr x.property.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)] at ht
  convert ht using 1
  ring

end Blocks

lemma payoffs_bounded (n : ℕ) :
    BddAbove {v | ∃ f : Profile n, (∀ i, Measurable (f i)) ∧
      v = min (probAllHeads f) (probAllTails f)} := by
  have : IsProbabilityMeasure (diceLaw n) := by unfold diceLaw; infer_instance
  refine ⟨1,?_⟩
  rintro _ ⟨f,_,rfl⟩
  apply le_trans (min_le_left _ _)
  unfold probAllHeads
  calc
    _ ≤ ∫ _u, (1:ℝ) ∂diceLaw n := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
        (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
      · exact Finset.prod_nonneg (fun i _ => (f i (fun d => u d.val)).property.1)
      · exact Finset.prod_le_one (fun i _ => (f i (fun d => u d.val)).property.1)
          (fun i _ => (f i (fun d => u d.val)).property.2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

theorem group_pairs_lower (hn : n = 3 + 2*m) : value n ∈ upperBounds (groupPairsValues m) := by
  obtain ⟨b⟩ := blocks_exist hn
  rintro _ ⟨a,ha,p,hp,rfl⟩
  let x : unitInterval := ⟨1-a,sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  let q : unitInterval := ⟨p,hp⟩
  refine le_trans (b := min (probAllHeads (b.play x q)) (probAllTails (b.play x q)))
    (min_le_min (b.heads_lower x q) ?_)
    (le_csSup (payoffs_bounded n) ⟨b.play x q,b.play_meas x q,rfl⟩)
  have h := b.tails_lower x q
  change (1-(1-a))^2 * (1+2*(1-a)) * (1-p)^m ≤ _ at h
  rw [show (1-(1-a))^2 * (1+2*(1-a)) = 3*a^2-2*a^3 by ring] at h
  exact h

theorem main_lower : ∀ n : ℕ, Odd n → 5 ≤ n →
    value n ∈ upperBounds (groupPairsValues ((n-3)/2)) := by
  rintro n ⟨k,hk⟩ hn
  exact group_pairs_lower (by omega)

end OMA.S_matching_pennies_pairwise_shared_dice

theorem OMA.solution : OMA.R_matching_pennies_pairwise_shared_dice_R2.H1 := by
  exact OMA.S_matching_pennies_pairwise_shared_dice.main_lower

example : ∀ n : ℕ, Odd n → 5 ≤ n →
    OMA.S_matching_pennies_pairwise_shared_dice.value n ∈
    upperBounds (OMA.S_matching_pennies_pairwise_shared_dice.groupPairsValues ((n-3)/2)) := OMA.solution
#print axioms OMA.solution
