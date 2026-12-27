import Mathlib

/-!
# Matching pennies with pairwise shared dice: the value for an odd number of players

Source: https://arxiv.org/abs/2601.18303 (Brice, Henzinger, Thejaswini, Dicey Games, v2:
the game of Section 6 and the odd case of Conjecture 32), in the refined form asked on the
problem page https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice

Let `n ≥ 2`. For each pair `{i, j} ⊆ {1, …, n}` let `u_ij` be an independent uniform random
variable on `[0, 1]` (a die), seen only by players `i` and `j`. Player `i` chooses a measurable
function `f_i : [0, 1]^(n-1) → [0, 1]` of the `n - 1` dice they see, and says Heads with
probability `f_i`, otherwise Tails (given the dice, the players randomise independently). The
Devil, who knows the functions but not the dice, names Heads or Tails, and the team wins if all
`n` players say what the Devil named. The value of the game is
`v_n = sup over f_1, …, f_n of min (E ∏_{i=1}^n f_i, E ∏_{i=1}^n (1 - f_i))`.
With `m = (n - 3) / 2`, is it true that
`v_n = max over a, p ∈ [0, 1] of min ((1 - a)^3 p^m, (3a^2 - 2a^3) (1 - p)^m)`
for every odd `n ≥ 5`?

The right-hand side is attained by one group of three players and `m` pairs: each player of the
group says Tails if at least one of the two dice shared inside the group is below `a`, and each
pair uses its common die to say Heads together with probability `p`; all other dice are ignored.
The paper solves `n = 3` (Theorem 6: value `β = 3α^2 - 2α^3 ≈ 0.2781`, where `α` is the root of
`X^3 - 3X + 1` in `[0, 1]`) and conjectures `v_n = 2^(-(n-3)/2) β` for odd `n` (Conjecture 32,
the case `a = α`, `p = 1/2` of the construction). For `n = 5` the construction does better:
`a = 44/125`, `p = 555632/1087073` give `295285625712/2123189453125 ≈ 0.1390764`, more than
`β/2 ≈ 0.13903`. The question asks whether the construction is optimal for every odd `n ≥ 5`.

Conventions:
- A yes/no question: `main` states the affirmative, as asked.
- Players are `Fin n` (numbered `0, …, n-1` instead of `1, …, n`). The dice are indexed by the
  unordered pairs of distinct players, `Die n = {s : Finset (Fin n) // s.card = 2}`. Player `i`
  sees exactly the `n - 1` dice `SeenDie n i = {d : Die n // i ∈ d.1}`: a roll
  `u : Die n → unitInterval` shows player `i` its restriction `fun d => u d.1`, so the die of
  `{i, j}` is seen by `i` and `j` only.
- `[0, 1]` is Mathlib's `unitInterval`, whose `volume` is Lebesgue measure on `[0, 1]`, a
  probability measure. The dice are independent: their joint law `diceLaw n` is
  `Measure.pi fun _ => volume`.
- A strategy of player `i` is `f i : (SeenDie n i → unitInterval) → unitInterval`, measurable for
  the product (Borel) σ-algebra: `f i r` is the probability that `i` says Heads when its dice
  show `r`. This follows the problem page, which lets players also randomise privately; the
  paper's Definition 3 uses deterministic strategies, the special case of `{0, 1}`-valued `f i`.
- Given the dice, the players randomise independently, so the probabilities that all say Heads,
  or all say Tails, are `E ∏ f_i` and `E ∏ (1 - f_i)` (`probAllHeads`, `probAllTails`: integrals
  of bounded measurable functions against `diceLaw n`). The Devil names the less likely of the
  two, so a profile is worth their minimum.
- `value n` is `v_n`: the `sSup` of these minima over all measurable profiles. The set is
  nonempty (constant strategies) and bounded above by `1`, so this is a genuine supremum.
- The maximum over `a, p ∈ [0, 1]` (a continuous function on a compact set, so attained) is
  stated with `IsGreatest`: `v_n` is one of the values `groupPairsValues m` and none exceeds it.
- `m = (n - 3) / 2` is natural-number division, exact for odd `n ≥ 5` (`m ≥ 1`); `p ^ m` and the
  other powers are natural-number powers of reals.

Not stated here: the even case of Conjecture 32 (`v_n = 2^(-n/2)` for even `n`), and `n = 3`,
which the paper settles.

Credit: @cenyejinxi
-/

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


/-! ## A read-two inequality for the exact product measure of the game -/
namespace ReadTwo
variable {n : ℕ}

abbrev Ω (n : ℕ) := Die n → unitInterval

private lemma prob_law (n : ℕ) : IsProbabilityMeasure (diceLaw n) := by
  unfold diceLaw
  infer_instance

private lemma unit_integrable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ := by
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf x).1]
  exact (hf x).2

private lemma unit_integral {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hf x).1, ?_⟩
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (hf x).1)
        (integrable_const _) (Filter.Eventually.of_forall fun x => (hf x).2)
    _ = 1 := by rw [integral_const,probReal_univ,one_smul]

private lemma unit_sq {a : ℝ} (h : a ∈ Set.Icc (0:ℝ) 1) : a^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩

private lemma unit_prod {a : Fin n → ℝ} (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, a i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
   Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

private def fresh (d : Die n) (z : Ω n × unitInterval) : Ω n :=
  Function.update z.1 d z.2

private lemma fresh_meas (d : Die n) : Measurable (fresh d) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e = d
  · subst e
    simpa only [fresh, Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : Ω n × unitInterval → unitInterval))
  · simp only [fresh, Function.update_of_ne he]
    exact (measurable_pi_apply _).comp measurable_fst

private lemma fresh_law (d : Die n) :
    Measure.map (fresh d) ((diceLaw n).prod volume) = diceLaw n := by
  symm
  unfold diceLaw
  apply Measure.pi_eq
  intro s hs
  let a : Finset (Die n) := Finset.univ.erase d
  have he : fresh d ⁻¹' (Set.univ.pi s) = ((a : Set (Die n)).pi s) ×ˢ (s d) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,
      Finset.mem_coe,a,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h
      exact ⟨fun e hd => by simpa only [fresh,Function.update_of_ne hd] using h e,
        by simpa only [fresh,Function.update_self] using h d⟩
    · rintro ⟨h,hd⟩ e
      by_cases h' : e = d
      · subst e
        simpa only [fresh,Function.update_self] using hd
      · simpa only [fresh,Function.update_of_ne h'] using h e h'
  rw [Measure.map_apply (fresh_meas d) (MeasurableSet.pi (Set.to_countable _) fun i _ => hs i),
    he, Measure.prod_prod, Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ d)

private lemma resample (d : Die n) {f : Ω n → ℝ} (h : Measurable f)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂diceLaw n) = ∫ x, (∫ y, f (fresh d (x,y))) ∂diceLaw n := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  have hi : Integrable (fun z => f (fresh d z)) ((diceLaw n).prod volume) :=
    unit_integrable (h.comp (fresh_meas d)) fun z => hf _
  have he := integral_map (μ := (diceLaw n).prod volume)
    (fresh_meas d).aemeasurable h.aestronglyMeasurable
  rw [fresh_law] at he
  exact he.trans (integral_prod _ hi)

private lemma cs {f g : unitInterval → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x * g x) ≤ Real.sqrt (∫ x, (f x)^2) * Real.sqrt (∫ x, (g x)^2) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := f) (g := g) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => (hf' x).1)
    (Filter.Eventually.of_forall fun x => (hg' x).1)
    (MemLp.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hf' x).1]
      exact (hf' x).2))
    (MemLp.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg' x).1]
      exact (hg' x).2))
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh

private noncomputable def smooth (d : Die n) (f : Ω n → ℝ) (u : Ω n) : ℝ :=
  Real.sqrt (∫ y, (f (fresh d (u,y)))^2)

private lemma smooth_meas (d : Die n) {f : Ω n → ℝ} (h : Measurable f) :
    Measurable (smooth d f) :=
  ((h.comp (fresh_meas d)).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable.sqrt

private lemma smooth_bounds (d : Die n) {f : Ω n → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (x : Ω n) : smooth d f x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (unit_integral (fun _ => unit_sq (hf _))).2⟩

private lemma smooth_norm (d : Die n) {f : Ω n → ℝ}
    (h : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∫ u, (smooth d f u)^2 ∂diceLaw n) = (∫ u, (f u)^2 ∂diceLaw n) := by
  rw [resample d (h.pow_const (2:ℕ)) fun x => unit_sq (hf x)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private def Supported (s : Finset (Die n)) (i : Fin n) (f : Ω n → ℝ) : Prop :=
  ∀ u v : Ω n, (∀ e ∈ s, i ∈ e.val → u e = v e) → f u = f v

private lemma smooth_support {d : Die n} {s : Finset (Die n)} {i : Fin n}
    {f : Ω n → ℝ} (h : Supported (insert d s) i f) : Supported s i (smooth d f) := by
  intro u v huv
  have hh (a : unitInterval) : f (fresh d (u,a)) = f (fresh d (v,a)) := by
    apply h
    intro e hes hi
    by_cases he : e = d
    · subst e
      simp [fresh]
    · simp only [fresh, Function.update_of_ne he]
      exact huv e ((Finset.mem_insert.mp hes).resolve_left he) hi
  simp only [smooth,hh]

private lemma untouched {s : Finset (Die n)} {i : Fin n}
    {f : Ω n → ℝ} (h : Supported s i f) {d : Die n} (hi : i ∉ d.val)
    (u : Ω n) (a : unitInterval) : f (fresh d (u,a)) = f u := by
  apply h
  intro e _ he
  have hne : e ≠ d := by rintro rfl; contradiction
  simp [fresh,hne]

private lemma split_two {i j : Fin n} (hne : i ≠ j) (v : Fin n → ℝ) :
    (∏ a, v a) = (v i * v j) * ∏ a ∈ (Finset.univ.erase i).erase j, v a := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  rw [mul_assoc,Finset.mul_prod_erase _ _ hj,Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

private lemma one_step (d : Die n) {s : Finset (Die n)}
    {f : Fin n → Ω n → ℝ} (hm : ∀ i, Measurable (f i))
    (hb : ∀ i u, f i u ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, Supported s i (f i)) (u : Ω n) :
    (∫ y, ∏ i, f i (fresh d (u,y))) ≤ ∏ i, smooth d (f i) u := by
  obtain ⟨i,j,hne,hd⟩ := Finset.card_eq_two.mp d.property
  let rest := (Finset.univ.erase i).erase j
  have fixed (a : Fin n) (ha : a ∈ rest) (y : unitInterval) :
      f a (fresh d (u,y)) = f a u := by
    apply untouched (hs a)
    rw [hd]
    simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at ha
    simp [ha.1,ha.2]
  have hprod (y : unitInterval) : (∏ a, f a (fresh d (u,y))) =
      (f i (fresh d (u,y))*f j (fresh d (u,y))) * ∏ a ∈ rest, f a u := by
    rw [split_two hne]
    congr 1
    exact Finset.prod_congr rfl fun a ha => fixed a ha y
  have he : (∏ a ∈ rest, smooth d (f a) u) = ∏ a ∈ rest, f a u := by
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [smooth,fixed a ha,integral_const,probReal_univ,one_smul,Real.sqrt_sq (hb a u).1]
  have hm' (a : Fin n) : Measurable (fun y => f a (fresh d (u,y))) :=
    (hm a).comp (measurable_update u)
  simp_rw [hprod]
  rw [integral_mul_const,split_two hne,he]
  exact mul_le_mul_of_nonneg_right
    (cs (hm' i) (hm' j) (fun _ => hb i _) (fun _ => hb j _))
    (Finset.prod_nonneg fun a _ => (hb a u).1)

private theorem read_two_aux (s : Finset (Die n)) (f : Fin n → Ω n → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i u, f i u ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i, Supported s i (f i)) :
    (∫ u, ∏ i, f i u ∂diceLaw n) ≤ ∏ i, Real.sqrt (∫ u, (f i u)^2 ∂diceLaw n) := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc (i : Fin n) (u : Ω n) : f i u = f i 0 :=
      hs i _ _ fun _ he => absurd he (Finset.notMem_empty _)
    have hc' : f = fun i _ => f i 0 := by ext i u; exact hc i u
    conv_lhs => rw [hc']
    conv_rhs => rw [hc']
    simp [integral_const,probReal_univ,Real.sqrt_sq (hb _ _).1]
  | @insert d t _ ih =>
    have hg (i : Fin n) := smooth_bounds d (hb i)
    have hg' (i : Fin n) := smooth_meas d (hm i)
    have hlast := ih (fun i => smooth d (f i)) hg' hg (fun i => smooth_support (hs i))
    simp_rw [fun i => smooth_norm d (hm i) (hb i)] at hlast
    refine le_trans ?_ hlast
    have hfm : Measurable (fun u => ∏ i, f i u) := Finset.measurable_prod _ fun i _ => hm i
    have hgm : Measurable (fun u => ∏ i, smooth d (f i) u) :=
      Finset.measurable_prod _ fun i _ => hg' i
    rw [resample d hfm (fun u => unit_prod fun i => hb i u)]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ =>
        Finset.prod_nonneg fun i _ => (hb i _).1
    · exact unit_integrable hgm fun u => unit_prod fun i => hg i u
    · exact Filter.Eventually.of_forall (one_step d hm hb hs)

theorem read_two (f : Fin n → Ω n → ℝ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i u, f i u ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i u v, (∀ e : Die n, i ∈ e.val → u e = v e) → f i u = f i v) :
    (∫ u, ∏ i, f i u ∂diceLaw n) ≤ ∏ i, Real.sqrt (∫ u, (f i u)^2 ∂diceLaw n) := by
  apply read_two_aux Finset.univ _ hm hb
  exact fun i u v huv => hs i u v (fun e => huv e (Finset.mem_univ _))

#print axioms read_two

/-- Integrated conditional variance from the private coins of player i. -/
noncomputable def noise (f : Profile n) (i : Fin n) : ℝ :=
  ∫ u, let p : ℝ := f i (fun d => u d.val)
       p * (1-p) ∂diceLaw n

theorem product_bound (f : Profile n) (hm : ∀ i, Measurable (f i)) :
    probAllHeads f * probAllTails f ≤ ∏ i, ((1:ℝ)/2 - noise f i) := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  let a := fun (i : Fin n) (u : Ω n) => (f i (fun d => u d.val) : ℝ)
  let b := fun (i : Fin n) (u : Ω n) => 1-a i u
  have am (i : Fin n) : Measurable (a i) :=
    measurable_subtype_coe.comp ((hm i).comp (measurable_pi_lambda _ fun d =>
      measurable_pi_apply d.val))
  have bm (i : Fin n) : Measurable (b i) := measurable_const.sub (am i)
  have ab (i : Fin n) (u : Ω n) : a i u ∈ Set.Icc (0:ℝ) 1 :=
    (f i (fun d => u d.val)).property
  have bb (i : Fin n) (u : Ω n) : b i u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (ab i u).2,sub_le_self _ (ab i u).1⟩
  have hs (i : Fin n) (u v : Ω n) (h : ∀ e : Die n, i ∈ e.val → u e = v e) :
      a i u = a i v := by
    have he : (fun d : SeenDie n i => u d.val) = fun d => v d.val :=
      funext fun d => h d.val d.property
    unfold a
    rw [he]
  have ha := read_two a am ab hs
  have ht := read_two b bm bb (fun i u v h => congrArg (fun z => 1-z) (hs i u v h))
  refine le_trans (mul_le_mul ha ht (integral_nonneg fun _ =>
    Finset.prod_nonneg fun i _ => (bb i _).1)
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)) ?_
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro i _
  have h1 : Integrable (fun u => (a i u)^2) (diceLaw n) :=
    unit_integrable ((am i).pow_const 2) fun u => unit_sq (ab i u)
  have h2 : Integrable (fun u => (b i u)^2) (diceLaw n) :=
    unit_integrable ((bm i).pow_const 2) fun u => unit_sq (bb i u)
  have h3 : Integrable (fun u => a i u*b i u) (diceLaw n) :=
    unit_integrable ((am i).mul (bm i)) fun u =>
      ⟨mul_nonneg (ab i u).1 (bb i u).1, mul_le_one₀ (ab i u).2 (bb i u).1 (bb i u).2⟩
  let A := ∫ u, (a i u)^2 ∂diceLaw n
  let B := ∫ u, (b i u)^2 ∂diceLaw n
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hadd : A+B+2*noise f i=1 := by
    change A+B+2*(∫ u, a i u * b i u ∂diceLaw n)=1
    unfold A B
    have hf12 : Integrable (fun u => (a i u)^2 + (b i u)^2) (diceLaw n) := h1.add h2
    have hf3 : Integrable (fun u => 2*(a i u*b i u)) (diceLaw n) := h3.const_mul 2
    rw [← integral_add h1 h2,← integral_const_mul,← integral_add hf12 hf3]
    have he (u : Ω n) : (a i u)^2+(b i u)^2+2*(a i u*b i u)=1 := by
      unfold b
      ring
    simp_rw [he]
    rw [integral_const,probReal_univ,one_smul]
  change Real.sqrt A * Real.sqrt B ≤ _
  nlinarith only [hadd,Real.sq_sqrt hA,Real.sq_sqrt hB,sq_nonneg (Real.sqrt A-Real.sqrt B)]

theorem product_bound_const (f : Profile n) (hm : ∀ i, Measurable (f i)) :
    probAllHeads f * probAllTails f ≤ ((1:ℝ)/2)^n := by
  have : IsProbabilityMeasure (diceLaw n) := prob_law n
  refine le_trans (product_bound f hm) ?_
  have hc : ((1:ℝ)/2)^n = ∏ _i : Fin n, ((1:ℝ)/2) := by simp
  rw [hc]
  apply Finset.prod_le_prod
  · intro i _
    unfold noise
    apply sub_nonneg.mpr
    calc
      _ ≤ ∫ _u, (1:ℝ)/2 ∂diceLaw n := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
          (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
        · exact mul_nonneg (f i (fun d => u d.val)).property.1
            (sub_nonneg.mpr (f i (fun d => u d.val)).property.2)
        · let p : ℝ := f i (fun d => u d.val)
          change p*(1-p) ≤ (1:ℝ)/2
          nlinarith [sq_nonneg (p-1/2)]
      _ = (1:ℝ)/2 := by rw [integral_const,probReal_univ,one_smul]
  · intro i _
    exact sub_le_self _ (integral_nonneg fun u =>
      mul_nonneg (f i (fun d => u d.val)).property.1
        (sub_nonneg.mpr (f i (fun d => u d.val)).property.2))

theorem value_upper (n : ℕ) : value n ≤ Real.sqrt (((1:ℝ)/2)^n) := by
  apply csSup_le
  · exact ⟨_,fun _ _ => (0 : unitInterval),fun _ => measurable_const,rfl⟩
  · rintro _ ⟨f,hf,rfl⟩
    have hp : 0 ≤ probAllHeads f :=
      integral_nonneg fun u => Finset.prod_nonneg fun i _ => (f i (fun d => u d.val)).property.1
    have hq : 0 ≤ probAllTails f := integral_nonneg fun u =>
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr (f i (fun d => u d.val)).property.2
    apply (Real.le_sqrt (le_min hp hq) (by positivity)).mpr
    rw [sq]
    exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp hq) hp).trans
      (product_bound_const f hf)

#print axioms product_bound
#print axioms value_upper

end ReadTwo

end OMA.S_matching_pennies_pairwise_shared_dice
